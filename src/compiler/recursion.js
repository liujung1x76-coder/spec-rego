// L033-recursion: rules and functions that depend on themselves, rego_recursion_error. The `recursion`
// stage reports every rule definition on a cycle of the dependency graph, in source order, as OPA
// v1.23.0's checkRecursion does: a cycle through a ref's variable term is only a possible one, and the
// error says what the variable would have to hold to close it. The seed's modules stage already reports
// the first short cycle it finds; a review of that failure stands this stage's full list in its place,
// or lets the compile go on when the bindings ahead of the ref narrow the cycle away.

import { onStageError } from '../core/compile.js';
import { CODES, RegoError, compileErrors } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { compareStrings } from '../core/value.js';
import { checkCalls } from './modules/calls.js';
import { checkRefs } from './modules/refs.js';
import { dynamicCause, dynamicCauseOf } from './recursion/cause.js';
import { buildGraph, hasCycle, reportOrder, ruleNodes, selfPath } from './recursion/graph.js';
import { assignCaptures } from './recursion/terms.js';

function recursionErrors(program) {
  const ordered = program.modules
    .map((mod, idx) => ({ mod, name: `module-${idx}.rego` }))
    .sort((a, b) => compareStrings(a.name, b.name))
    .map((entry) => entry.mod);
  assignCaptures(ordered);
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

// The seed's modules stage stops at the first cycle of fewer than three rule sets, without the
// narrowing the bindings ahead of a ref give it. When it fails that way and a cycle stands, the full
// list OPA reports replaces its one error in place, so the reviews after this one still run: a
// locals refusal (`arg x redeclared`) is OPA's before recursion, and it must still preempt. When the
// narrowing leaves no cycle, the refusal is none of OPA's: the check families the seed's stop cut
// short run here, and the compile goes on to the stages after `modules`.
onStageError((name, error, program) => {
  if (name !== 'modules' || !(error instanceof RegoError)) return false;
  if (!error.errors.some((e) => e.code === CODES.recursion)) return false;
  const errors = recursionErrors(program);
  if (errors.length > 0) {
    Object.assign(error, { code: errors[0].code, message: errors[0].message, errors });
    return false;
  }
  const ordered = program.modules
    .map((mod, idx) => ({ mod, name: `module-${idx}.rego` }))
    .sort((a, b) => compareStrings(a.name, b.name))
    .map((entry) => entry.mod);
  const rest = [];
  checkCalls(ordered, program.tree, program.query, rest, 'kinds');
  if (rest.length === 0) checkRefs(ordered, program.tree, program.query, rest);
  if (rest.length > 0) throw compileErrors(rest);
  return true;
});
