// The rule dependency graph for L033-recursion, as OPA builds it (ast.NewGraph): a node per rule
// definition, an else clause a node of its own, an edge from a rule to every rule a data ref in its head
// or body may select. A ref's variable segments are narrowed by the values the body proves ahead of it;
// an edge no ref selects outright is dynamic, and the ref behind it is kept so a may-be-recursion error
// can say what would close the cycle.

import { refPathText } from '../../core/text.js';
import { compareStrings, equal } from '../../core/value.js';
import { expandPath, knownBefore, orderedVarBindings, varOrigins } from './bindings.js';
import { collectLiteralVars, collectTermVars, termText, walkLiteralRefs, walkTermRefs } from './terms.js';

// A rule definition as a graph node: its full ref segments (package, name, head path), the text OPA
// writes that ref with, and its else chain. `order` is module file-name order, then source order.
function makeNode(rule, pkgPath, order) {
  const segs = [
    ...pkgPath.map((value) => ({ kind: 'Scalar', value })),
    { kind: 'Scalar', value: rule.ref.head.name },
    ...rule.ref.path,
  ];
  const ground = [];
  for (const seg of segs) {
    if (seg.kind !== 'Scalar') break;
    ground.push(seg.value);
  }
  return {
    rule,
    segs,
    ground,
    order,
    text: `data${segs.map((seg) => (seg.kind === 'Scalar'
      ? refPathText([seg.value]).slice(4)
      : `[${termText(seg)}]`)).join('')}`,
    else: null,
    line: rule.line ?? 0,
    main: true,
    deps: [],
    dynamic: [],
    edges: [],
  };
}

function orderedModules(modules) {
  return modules
    .map((mod, idx) => ({ mod, name: `module-${idx}.rego` }))
    .sort((a, b) => compareStrings(a.name, b.name))
    .map((entry) => entry.mod);
}

/** Every rule definition of the program as a graph node, else chains linked, in source order. */
export function ruleNodes(program) {
  const nodes = [];
  let order = 0;
  for (const mod of orderedModules(program.modules)) {
    const pkgPath = mod.package.path.map((s) => s.value);
    for (const rule of mod.rules) {
      let parent = null;
      for (let r = rule; r !== null && r !== undefined; r = r.else) {
        const node = makeNode(r === rule ? rule : { ...r, ref: rule.ref, args: rule.args, key: rule.key }, pkgPath, order);
        node.main = r === rule;
        if (r !== rule) node.line = rule.line ?? node.line;
        order += 1;
        if (parent !== null) parent.else = node;
        parent = node;
        nodes.push(node);
      }
    }
  }
  return nodes;
}

// The order OPA reports rules in: its compile errors are sorted by location, so module file-name
// order, then source order within the module, an else clause after its rule.
export function reportOrder(nodes) {
  return [...nodes].sort((a, b) => a.order - b.order);
}

// Whether a ref path may select a rule: at every position both hold, a constant segment of the ref must
// equal a constant segment of the rule's ref; anything else may match.
function maySelect(path, node) {
  const n = Math.min(path.length, node.segs.length);
  for (let i = 0; i < n; i++) {
    if (path[i].kind === 'Scalar' && node.segs[i].kind === 'Scalar' && !equal(path[i].value, node.segs[i].value)) {
      return false;
    }
  }
  return true;
}

// Whether `path` selects `node` whatever its variable terms hold. A variable not in `bound` that occurs
// once in the path enumerates every child like a wildcard; any other non-constant segment may or may
// not select the rule, and its position is collected when `positions` is given. A variable segment of
// the rule's own ref matches anything.
export function selectsOutright(path, node, bound, positions) {
  let outright = true;
  const n = Math.min(path.length, node.segs.length);
  for (let i = 0; i < n; i++) {
    if (node.segs[i].kind !== 'Scalar') continue;
    const seg = path[i];
    if (seg.kind === 'Var' && !bound.has(seg.name) && path.filter((s) => s.kind === 'Var' && s.name === seg.name).length === 1) {
      continue;
    }
    if (seg.kind === 'Scalar') {
      if (!equal(seg.value, node.segs[i].value)) return false;
      continue;
    }
    if (positions === null) return false;
    outright = false;
    positions.push(i);
  }
  return outright;
}

// The variables that may have a value when the body literal at `index` is evaluated: the head's, which a
// caller can bind, and those in the literals ahead of it.
function varsBefore(rule, index) {
  const vars = new Set();
  for (const seg of rule.ref.path) collectTermVars(seg, vars);
  for (const arg of rule.args ?? []) collectTermVars(arg, vars);
  if (rule.key) collectTermVars(rule.key, vars);
  if (rule.value) collectTermVars(rule.value, vars);
  rule.body.slice(0, index).forEach((lit) => collectLiteralVars(lit, vars));
  return vars;
}

function recordDeps(node, mains, visitRef) {
  const rule = node.rule;
  let bindings = null;
  const at = (index, phase) => (ref) => {
    const hasVar = ref.path.some((seg) => seg.kind !== 'Scalar');
    if (!hasVar) {
      visitRef(ref, ref.path, index, null, phase, mains.filter((m) => maySelect(ref.path, m)));
      return;
    }
    if (bindings === null) bindings = orderedVarBindings(rule.body);
    const known = knownBefore(bindings, index);
    const bound = varsBefore(rule, index);
    // Expansion also folds a constant segment (`["p"][0]`, `["p"]`) to the value it holds, so a
    // segment that cannot equal a rule's segment selects nothing, as OPA's graph has it.
    const expanded = expandPath(ref.path, known);
    const sel = expanded.length === 1 ? expanded[0] : ref.path;
    for (const path of expanded) {
      visitRef(ref, sel, index, bound, phase, mains.filter((m) => maySelect(path, m)));
    }
  };
  // A head term the safety stage hoisted into the body (`__local_rN__ = <term>`, the local standing in
  // the head) still counts as evaluated after the whole body, as OPA's graph has the head ref.
  const headLocals = new Set();
  for (const seg of rule.ref.path) if (seg.kind === 'Var') headLocals.add(seg.name);
  if (rule.key?.kind === 'Var') headLocals.add(rule.key.name);
  if (rule.value?.kind === 'Var') headLocals.add(rule.value.name);
  const hoisted = (lit) => {
    if (lit.kind !== 'Expr' || lit.term.kind !== 'Call') return false;
    if (lit.term.target?.kind !== 'builtin' || !['eq', 'assign'].includes(lit.term.target.name)) return false;
    return lit.term.args.some((arg) => arg.kind === 'Var'
      && /^__local_r\d+__$/.test(arg.name) && headLocals.has(arg.name));
  };
  rule.body.forEach((lit, index) => {
    if (hoisted(lit)) walkLiteralRefs(lit, at(rule.body.length, 'head'));
    else walkLiteralRefs(lit, at(index, 'body'));
  });
  // A head ref counts as evaluated after the whole body, so every binding in the body narrows it.
  const headAt = at(rule.body.length, 'head');
  for (const seg of rule.ref.path) walkTermRefs(seg, headAt);
  if (rule.key) walkTermRefs(rule.key, headAt);
  if (rule.value) walkTermRefs(rule.value, headAt);
  for (const arg of rule.args ?? []) walkTermRefs(arg, headAt);
}

/** Builds the dependency graph over `nodes`: edges, and the dynamic refs behind the edges no ref selects outright. */
export function buildGraph(nodes) {
  const mains = nodes.filter((node) => node.main);
  for (const node of nodes) {
    recordDeps(node, mains, (ref, sel, index, bound, phase, targets) => {
      for (const target of targets) {
        const outright = bound === null || selectsOutright(sel, target, bound, null);
        node.deps.push({ ref, sel, index, bound, phase, target, outright });
      }
    });
    orderEdges(node);
    recordDynamic(node);
  }
  return nodes;
}

// Edge order for the cycle search: a direct ref's edges before a variable ref's, the rule itself
// first among them, then head before body, each in dependency order.
function orderEdges(node) {
  const ranked = node.deps.map((dep, i) => ({
    dep,
    rank: [
      dep.bound === null ? 0 : 1,
      dep.bound === null && dep.target === node ? 0 : 1,
      dep.phase === 'head' ? 0 : 1,
      i,
    ],
  }));
  ranked.sort((a, b) => {
    for (let i = 0; i < a.rank.length; i++) {
      if (a.rank[i] !== b.rank[i]) return a.rank[i] - b.rank[i];
    }
    return 0;
  });
  const seen = new Set();
  for (const { dep } of ranked) {
    for (let n = dep.target; n !== null; n = n.else) {
      if (!seen.has(n)) {
        seen.add(n);
        node.edges.push(n);
      }
    }
  }
}

function recordDynamic(node) {
  if (!node.deps.some((dep) => !dep.outright)) return;
  const outrightTargets = new Set(node.deps.filter((dep) => dep.outright).map((dep) => dep.target));
  for (const dep of node.deps) {
    if (outrightTargets.has(dep.target)) continue;
    const last = node.dynamic[node.dynamic.length - 1];
    if (last === undefined || last.ref !== dep.ref) {
      node.dynamic.push({
        ref: dep.ref,
        sel: dep.sel,
        index: dep.index,
        bound: dep.bound,
        origins: varOrigins(node.rule, dep.index, dep.sel),
        targets: [],
      });
    }
    node.dynamic[node.dynamic.length - 1].targets.push(dep.target);
  }
}

/** Whether the graph has any cycle at all. */
export function hasCycle(nodes) {
  const indegree = new Map(nodes.map((node) => [node, 0]));
  for (const node of nodes) {
    for (const edge of node.edges) indegree.set(edge, indegree.get(edge) + 1);
  }
  const queue = nodes.filter((node) => indegree.get(node) === 0);
  let removed = 0;
  while (queue.length > 0) {
    const node = queue.pop();
    removed += 1;
    for (const edge of node.edges) {
      indegree.set(edge, indegree.get(edge) - 1);
      if (indegree.get(edge) === 0) queue.push(edge);
    }
  }
  return removed < nodes.length;
}

/** A path from `start` back to itself along edges `keep` admits, or null: OPA's depth-first search. */
export function selfPath(start, keep) {
  const visited = new Set([start]);
  const path = [start];
  const frames = [{ node: start, idx: 0 }];
  while (frames.length > 0) {
    const frame = frames[frames.length - 1];
    if (frame.idx >= frame.node.edges.length) {
      frames.pop();
      path.pop();
      continue;
    }
    const edge = frame.node.edges[frame.idx];
    frame.idx += 1;
    if (!keep(frame.node, edge)) continue;
    if (edge === start) return [...path, start];
    if (visited.has(edge)) continue;
    visited.add(edge);
    path.push(edge);
    frames.push({ node: edge, idx: 0 });
  }
  return null;
}

