// Why a may-be-recursion error says what it says, for L033-recursion: the first dynamic edge on the
// cycle, the values its ref's terms would need to select the rule it may close on, and where those
// terms get their values. Past two conditions, or when a condition cannot hold as stated, the error
// only names the ref.

import { refPathText, textOf } from '../../core/text.js';
import { equal } from '../../core/value.js';
import { builtinMayReturn, valueMembers } from './bindings.js';
import { selectsOutright } from './graph.js';
import { dataRefText, termText } from './terms.js';

const MAX_CAUSE_CONDITIONS = 2;
const MAX_ORIGIN_MEMBERS = 5;

/** The dynamic ref that may make `from` depend on `to`, or null when that edge is outright. */
export function dynamicCauseOf(from, to) {
  for (const dyn of from.dynamic) {
    for (const target of dyn.targets) {
      for (let n = target; n !== null; n = n.else) {
        if (n === to) return dyn;
      }
    }
  }
  return null;
}

function originNote(dyn, from, cond) {
  const seg = dyn.ref.path[cond.pos];
  if (seg.kind === 'Template') return `${termText(seg)} is computed by internal.template_string`;
  if (seg.kind === 'Call') {
    return seg.target?.kind === 'builtin' && seg.infix == null
      ? `${termText(seg)} is computed by ${seg.target.name}`
      : '';
  }
  if (seg.kind === 'Ref') {
    return seg.head.kind === 'Var' && seg.head.name === 'data' ? "rule values aren't known at compile time" : '';
  }
  if (seg.kind !== 'Var') return '';
  const origin = dyn.origins.get(seg.name);
  if (origin === undefined) return '';
  const term = termText(seg);
  switch (origin.kind) {
    case 'input':
      return `${term} comes from input${origin.path.map((v) => refPathText([v]).slice(4)).join('')}`;
    case 'rule':
      return `${term} comes from rule ${refPathText(origin.path)}, whose value isn't known at compile time`;
    case 'collection': {
      const members = valueMembers(origin.collection);
      return members.length > MAX_ORIGIN_MEMBERS
        ? `${term} is one of ${members.length} values`
        : `${term} is one of ${textOf(origin.collection)}`;
    }
    case 'builtin':
      return `${term} is computed by ${origin.builtin}`;
    case 'headKey':
      return `${term} is a key of ${from.text}`;
    case 'headArg':
      return `${term} is an argument of ${from.text}`;
    default:
      return '';
  }
}

function causeConditions(dyn, target) {
  const positions = [];
  selectsOutright(dyn.sel, target, dyn.bound, positions);
  const conds = [];
  for (const pos of positions) {
    const term = dyn.ref.path[pos];
    const value = target.segs[pos].value;
    const existing = conds.find((c) => termText(c.term) === termText(term));
    if (existing === undefined) conds.push({ pos, term, value });
    else if (!equal(existing.value, value)) return null;
  }
  return conds;
}

function unchecked(dyn, conds) {
  return conds.some((cond) => {
    const seg = dyn.ref.path[cond.pos];
    if (seg.kind === 'Call' && seg.target?.kind === 'builtin') {
      return !builtinMayReturn(seg.target.name, cond.value);
    }
    if (seg.kind !== 'Var') return false;
    const origin = dyn.origins.get(seg.name);
    if (origin === undefined) return false;
    if (origin.kind === 'collection') {
      return !valueMembers(origin.collection).some((m) => equal(m, cond.value));
    }
    if (origin.kind === 'builtin') return !builtinMayReturn(origin.builtin, cond.value);
    return false;
  });
}

/** The cause of the first dynamic edge on `path`, as OPA appends it to a may-be-recursion error. */
export function dynamicCause(path) {
  for (let i = 1; i < path.length; i++) {
    const dyn = dynamicCauseOf(path[i - 1], path[i]);
    if (dyn === null) continue;
    const target = path[i];
    const ref = dataRefText(dyn.ref.path, Math.min(dyn.ref.path.length, target.segs.length));
    const inPart = i > 1 ? ` in ${path[i - 1].text}` : '';
    const conds = causeConditions(dyn, target);
    if (conds === null || conds.length === 0 || conds.length > MAX_CAUSE_CONDITIONS || unchecked(dyn, conds)) {
      return ` (${ref}${inPart} could refer to ${target.text})`;
    }
    const spelled = conds.map((cond) => {
      const note = originNote(dyn, path[i - 1], cond);
      return `${termText(cond.term)} is ${textOf(cond.value)}${note === '' ? '' : ` (${note})`}`;
    });
    return ` (${ref}${inPart} refers to ${target.text} if ${spelled.join(' and ')})`;
  }
  return '';
}
