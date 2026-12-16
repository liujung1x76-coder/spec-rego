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

// Where a recoverable error sits, for sorting it beside recursion errors: the rule that declares the
// variable it names. Errors carry no location in this program, so the rule's line stands in.
function recoverableSite(program, error) {
  const name = error.message.match(/^(?:declared|assigned) var (\S+) unused$/)?.[1]
    ?? error.message.match(/^unused argument (\S+?)(?:\.|$)/)?.[1];
  let order = 0;
  for (const mod of orderedModules(program)) {
    for (const rule of mod.rules) {
      for (let r = rule; r !== null && r !== undefined; r = r.else) {
        const declares = name !== undefined && new RegExp(`\\b(?:some|every)\\b[^;{]*\\b${name}\\b|\\b${name}\\s*:=`).test(r.text ?? '');
        if (declares) return { order, line: r.line ?? rule.line ?? 0 };
        order += 1;
      }
    }
  }
  return { order: -1, line: 0 };
}

// Prior recoverable errors and `errors` in OPA's location order (module, then line, stable).
function combined(program, prior, errors) {
  const tagged = [
    ...prior.map((e, i) => ({ e, ...recoverableSite(program, e), rank: 1, seq: i })),
    ...errors.map((e, i) => ({ e, order: e.order ?? Number.MAX_SAFE_INTEGER, line: e.line ?? 0, rank: 0, seq: i })),
  ];
  tagged.sort((a, b) => a.line - b.line || a.order - b.order || a.rank - b.rank || a.seq - b.seq);
  return tagged.map(({ e }) => ({ code: e.code, message: e.message }));
}

// Runs the stages after `name` up to safety, as OPA does before recursion. Recoverable errors are
// collected; an unrecoverable one is thrown with them, preempting recursion.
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
      throw compileErrors(combined(program, prior, error.errors));
    }
  }
  return prior;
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
  const recoverableOnly = BEFORE_RECURSION.includes(name)
    && error.errors.every((e) => RECOVERABLE.test(e.message));
  if (!modulesCycle && !recoverableOnly) return false;
  const prior = runBeforeRecursion(program, name, recoverableOnly ? [...error.errors] : []);
  const errors = recursionErrors(program);
  if (errors.length > 0) throw compileErrors(combined(program, prior, errors));
  if (prior.length > 0) throw compileErrors(combined(program, prior, []));
  if (!modulesCycle) return false;
  const rest = [];
  checkCalls(orderedModules(program), program.tree, program.query, rest, 'kinds');
  if (rest.length === 0) checkRefs(orderedModules(program), program.tree, program.query, rest);
  if (rest.length > 0) throw compileErrors(rest);
  return true;
});

