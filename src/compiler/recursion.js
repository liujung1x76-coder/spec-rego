// L033-recursion: rules and functions that depend on themselves, rego_recursion_error. The `recursion`
// stage reports every rule definition on a cycle of the dependency graph, in source order, as OPA
// v1.23.0's checkRecursion does: a cycle through a ref's variable term is only a possible one, and the
// error says what the variable would have to hold to close it. The seed's modules stage already reports
// the first short cycle it finds; a review of that failure stands this stage's full list in its place,
// or lets the compile go on when the bindings ahead of the ref narrow the cycle away.

import { onStageError } from '../core/compile.js';
import { CODES, RegoError, compileErrors } from '../core/errors.js';
import { defineStage, stageOf } from '../core/registry.js';
import { compareStrings } from '../core/value.js';
import { checkCalls } from './modules/calls.js';
import { checkRefs } from './modules/refs.js';
import { dynamicCause, dynamicCauseOf } from './recursion/cause.js';
import { buildGraph, hasCycle, reportOrder, ruleNodes, selfPath } from './recursion/graph.js';
import { assignCaptures } from './recursion/captures.js';

function orderedModules(program) {
  return program.modules
    .map((mod, idx) => ({ mod, name: `module-${idx}.rego` }))
    .sort((a, b) => compareStrings(a.name, b.name))
    .map((entry) => entry.mod);
}

function recursionErrors(program) {
  assignCaptures(orderedModules(program));
  const nodes = buildGraph(ruleNodes(program));
  if (!hasCycle(nodes)) return [];
  const errors = [];
  for (const node of reportOrder(nodes)) {
    let path = selfPath(node, () => true);
    if (path === null) continue;
    let kind = 'is recursive';
    let cause = '';
    const dynamic = path.some((from, i) => i > 0 && dynamicCauseOf(path[i - 1], from) !== null);
    if (dynamic) {
      // The first cycle found may pass through a variable term ahead of an outright one.
      const outright = selfPath(node, (from, to) => dynamicCauseOf(from, to) === null);
      if (outright !== null) {
        path = outright;
      } else {
        kind = 'may be recursive';
        cause = dynamicCause(path);
      }
    }
    errors.push({
      code: CODES.recursion,
      message: `rule ${node.text} ${kind}: ${path.map((n) => n.text).join(' -> ')}${cause}`,
      order: node.order,
      line: node.line ?? node.rule.line ?? 0,
    });
  }
  return errors;
}

// checkRecursion(program): the `recursion` stage: every cycle of the rule graph reported.
export function checkRecursion(program) {
  const errors = recursionErrors(program);
  if (errors.length > 0) throw compileErrors(errors);
}

defineStage('recursion', checkRecursion);

// OPA records some errors and compiles on: an unused declared or assigned variable, an unused
// argument. Those stand beside a later stage's errors, the whole list sorted by location. Every
// other error stops the compile after its stage, so it preempts recursion when its stage is earlier.
const RECOVERABLE = /^(declared var .+ unused|assigned var .+ unused|unused argument .+)$/;
const BEFORE_RECURSION = ['imports', 'modules', 'locals', 'declarations', 'annotations', 'conflicts', 'functions', 'safety'];

// Where an error sits, for sorting recoverable errors beside a later stage's: errors carry no
// location in this program, so the rule that declares the variable, calls the undefined function
// or first defines the conflicting rule stands in, at the column of the name in the rule's text.
function ruleEntries(program) {
  const entries = [];
  for (const mod of orderedModules(program)) {
    for (const rule of mod.rules) {
      for (let r = rule; r !== null && r !== undefined; r = r.else) {
        entries.push({ rule, r, order: entries.length, line: r.line ?? rule.line ?? 0, text: r.text ?? '' });
      }
    }
  }
  return entries;
}

function siteAt(entry, index) {
  const before = entry.text.slice(0, index);
  return {
    order: entry.order,
    line: entry.line + (before.match(/\n/g)?.length ?? 0),
    col: index - before.lastIndexOf('\n') - 1,
  };
}

const escapeRegExp = (text) => text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

// The `occurrence`-th match of `pattern` in the rules' texts, at the match of `name` within it.
function findSite(program, pattern, name, occurrence) {
  let seen = 0;
  for (const entry of ruleEntries(program)) {
    for (const match of entry.text.matchAll(new RegExp(pattern, 'gm'))) {
      if (seen === occurrence) return siteAt(entry, match.index + match[0].lastIndexOf(name));
      seen += 1;
    }
  }
  return null;
}

function recoverableSite(program, error, occurrence) {
  const name = error.message.match(/^(?:declared|assigned) var (\S+) unused$/)?.[1]
    ?? error.message.match(/^unused argument (\S+?)(?:\.|$)/)?.[1];
  if (name === undefined) return { order: -1, line: 0, col: 0 };
  const pattern = `\\b(?:some|every)\\b[^}]*?\\b${escapeRegExp(name)}\\b|\\b${escapeRegExp(name)}\\s*:=`;
  return findSite(program, pattern, name, occurrence) ?? { order: -1, line: 0, col: 0 };
}

function errorSite(program, error, occurrence) {
  if (error.line !== undefined) return { order: error.order ?? Number.MAX_SAFE_INTEGER, line: error.line, col: 0 };
  const undef = error.message.match(/^undefined function (\S+)$/)?.[1];
  if (undef !== undefined) {
    return findSite(program, `\\b${escapeRegExp(undef)}\\s*\\(`, undef, occurrence)
      ?? { order: Number.MAX_SAFE_INTEGER, line: 0, col: 0 };
  }
  const conflict = error.message.match(/^conflicting rules data(?:\.[A-Za-z_$][\w$]*)*\.([A-Za-z_$][\w$]*)(?:\[.*\])? found$/)?.[1];
  if (conflict !== undefined) {
    return findSite(program, `^\\s*(?:default\\s+)?${escapeRegExp(conflict)}\\b`, conflict, 0)
      ?? { order: Number.MAX_SAFE_INTEGER, line: 0, col: 0 };
  }
  const unsafe = error.message.match(/^var (\S+) is unsafe$/)?.[1];
  if (unsafe !== undefined) {
    return findSite(program, `\\b${escapeRegExp(unsafe)}\\b`, unsafe, occurrence)
      ?? { order: Number.MAX_SAFE_INTEGER, line: 0, col: 0 };
  }
  return { order: Number.MAX_SAFE_INTEGER, line: 0, col: 0 };
}

// Prior recoverable errors and `errors` in OPA's location order (line, then column, stable).
function combined(program, prior, errors) {
  const occurrence = (list, i) => list.slice(0, i).filter((e) => e.code === list[i].code && e.message === list[i].message).length;
  const tagged = [
    ...prior.map((e, i) => ({ e, ...recoverableSite(program, e, occurrence(prior, i)), rank: 1, seq: i })),
    ...errors.map((e, i) => ({ e, ...errorSite(program, e, occurrence(errors, i)), rank: 0, seq: i })),
  ];
  tagged.sort((a, b) => a.line - b.line || a.col - b.col || a.order - b.order || a.rank - b.rank || a.seq - b.seq);
  return tagged.map(({ e }) => ({ code: e.code, message: e.message }));
}

// Runs the stages after `name` up to safety, as OPA does before recursion. Recoverable errors are
// collected; an unrecoverable stage's errors come back as `blocked`, preempting recursion.
function runBeforeRecursion(program, name, prior) {
  const rest = BEFORE_RECURSION.slice(BEFORE_RECURSION.indexOf(name) + 1);
  for (const stage of rest) {
    const fn = stageOf(stage);
    if (fn === undefined) continue;
    try {
      fn({ modules: program.modules, query: [], tree: program.tree });
    } catch (error) {
      if (!(error instanceof RegoError)) throw error;
      if (error.errors.every((e) => RECOVERABLE.test(e.message))) {
        // The locals and declarations stages report the same unused variables; keep one copy.
        for (const e of error.errors) {
          const seen = prior.filter((p) => p.code === e.code && p.message === e.message).length;
          const inStage = error.errors.filter((p) => p.code === e.code && p.message === e.message).length;
          if (seen < inStage && !prior.some((p, i) => p.code === e.code && p.message === e.message && i >= prior.length - seen)) {
            prior.push(e);
          }
        }
        continue;
      }
      return { prior, blocked: error.errors };
    }
  }
  return { prior, blocked: null };
}

// The seed's modules stage stops at the first cycle of fewer than three rule sets, without the
// narrowing the bindings ahead of a ref give it. When it fails that way, the stages OPA runs before
// recursion run here first: their unrecoverable errors preempt, their recoverable ones stand beside
// the full recursion list that replaces the modules error. When the narrowing leaves no cycle, the
// refusal is none of OPA's: the check families the seed's stop cut short run here, and the compile
// goes on to the stages after `modules`. The same holds when an earlier stage fails only with
// recoverable errors: OPA compiles on to recursion and reports both.
onStageError((name, error, program) => {
  if (!(error instanceof RegoError)) return false;
  const modulesCycle = name === 'modules' && error.errors.some((e) => e.code === CODES.recursion);
  // The seed's modules stage also stops at a conflicting rule or an undefined function, checks OPA
  // runs after rewriting locals: a recoverable unused variable, or a misused local, stands beside
  // or before that error in location order, and recursion preempts a type error of a later stage.
  // Running the stages before recursion here finds which of those OPA reports; when none of them
  // applies, the modules error stands as it did.
  const modulesType = name === 'modules' && error.errors.every((e) => e.code === CODES.type);
  const recoverableOnly = BEFORE_RECURSION.includes(name)
    && error.errors.every((e) => RECOVERABLE.test(e.message));
  if (!modulesCycle && !recoverableOnly && !modulesType) return false;
  const { prior, blocked } = runBeforeRecursion(program, name, recoverableOnly ? [...error.errors] : []);
  if (blocked !== null) {
    // A misused local, and any error beside a recoverable one, is OPA's report; a lone conflict,
    // undefined function or unsafe variable leaves the modules error to the reviews after this one,
    // which refine its list (the type checker's ordering of undefined functions, say).
    if (!modulesType || prior.length > 0 || blocked.some((e) => e.code === CODES.compile)) {
      throw compileErrors(combined(program, prior, blocked));
    }
    return false;
  }
  const errors = recursionErrors(program);
  if (errors.length > 0) throw compileErrors(combined(program, prior, errors));
  if (prior.length > 0 && !modulesType) throw compileErrors(combined(program, prior, []));
  if (!modulesCycle) return false;
  const rest = [];
  checkCalls(orderedModules(program), program.tree, program.query, rest, 'kinds');
  if (rest.length === 0) checkRefs(orderedModules(program), program.tree, program.query, rest);
  if (rest.length > 0) throw compileErrors(rest);
  return true;
});

