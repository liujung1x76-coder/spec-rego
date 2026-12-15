// Term helpers for L033-recursion: the constant value of a term, the text OPA writes a term with in a
// recursion error's cause, and the variable names a term or literal mentions.

import { textOf } from '../../core/text.js';
import { objectOf, setOf } from '../../core/value.js';

const IDENT_SEG = /^[a-zA-Z_][a-zA-Z0-9_]*$/;
const KEYWORDS = new Set('as contains default else every false if import in not null package some true with'.split(' '));

/** The value of a constant term, or undefined when the term is not constant. */
export function constantValue(term) {
  switch (term?.kind) {
    case 'Scalar':
      return term.value;
    case 'ArrayTerm': {
      const items = term.items.map(constantValue);
      return items.includes(undefined) ? undefined : Object.freeze(items);
    }
    case 'SetTerm': {
      const items = term.items.map(constantValue);
      return items.includes(undefined) ? undefined : setOf(items);
    }
    case 'ObjectTerm': {
      const pairs = term.entries.map(([k, v]) => [constantValue(k), constantValue(v)]);
      return pairs.some(([k, v]) => k === undefined || v === undefined) ? undefined : objectOf(pairs);
    }
    case 'Template':
      return term.parts.every((p) => typeof p === 'string') ? term.parts.join('') : undefined;
    default:
      return undefined;
  }
}

/** A variable's name as OPA writes it back: a wildcard is `_`, a declared local its source name. */
export function varText(name, text) {
  if (name.startsWith('_$')) return '_';
  if (/^__localq?\d+__$/.test(name)) return text ?? name;
  return name;
}

function segmentText(seg) {
  if (seg.kind === 'Scalar' && typeof seg.value === 'string' && IDENT_SEG.test(seg.value) && !KEYWORDS.has(seg.value)) {
    return `.${seg.value}`;
  }
  return `[${termText(seg)}]`;
}

/** The text of a ref: its head, then each segment dotted or bracketed as OPA's Ref String() writes it. */
export function refText(ref) {
  return termText(ref.head) + ref.path.map(segmentText).join('');
}

/** The text of the first `count` segments of a data ref, as a recursion cause quotes it. */
export function dataRefText(path, count) {
  return `data${path.slice(0, count).map(segmentText).join('')}`;
}

function callText(call) {
  if (call.infix !== null && call.infix !== undefined && call.args.length === 2) {
    return `${termText(call.args[0])} ${call.infix} ${termText(call.args[1])}`;
  }
  return `${refText(call.fn)}(${call.args.map(termText).join(', ')})`;
}

// OPA rewrites a call or template segment of a data ref into a capture variable `__localN__`, numbered
// after every declared local of the program; the recursion cause quotes that name, not the call. The
// map from segment term to capture name is set for one compile by `assignCaptures`.
let captures = new Map();

export function captureText(term) {
  return captures.get(term);
}

function declaredInBody(body, names) {
  let extra = 0;
  for (const lit of body) extra += declaredInLiteral(lit, names);
  return extra;
}

function declaredInTerm(term, names) {
  if (!term || typeof term !== 'object') return 0;
  let extra = 0;
  const walk = (t) => { extra += declaredInTerm(t, names); };
  switch (term.kind) {
    case 'ArrayCompr':
    case 'SetCompr':
      walk(term.term);
      extra += declaredInBody(term.body, names);
      break;
    case 'ObjectCompr':
      walk(term.key);
      walk(term.value);
      extra += declaredInBody(term.body, names);
      break;
    case 'Ref':
      walk(term.head);
      term.path.forEach(walk);
      break;
    case 'Call':
      walk(term.fn);
      term.args.forEach(walk);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      term.items.forEach(walk);
      break;
    case 'ObjectTerm':
      for (const [k, v] of term.entries) { walk(k); walk(v); }
      break;
    case 'Template':
      for (const part of term.parts) if (typeof part !== 'string') walk(part);
      break;
    default:
      break;
  }
  return extra;
}

function patternVars(term, names) {
  const vars = new Set();
  collectTermVars(term, vars);
  for (const name of vars) if (!name.startsWith('_$')) names.add(name);
}

function declaredInLiteral(lit, names) {
  let extra = 0;
  if (lit.kind === 'Some') {
    for (const v of lit.vars) names.add(v.name);
  } else if (lit.kind === 'SomeIn' || lit.kind === 'Every') {
    if (lit.key) patternVars(lit.key, names);
    patternVars(lit.value, names);
    // OPA's rewrite of a value-only `some x in xs` brings two internal locals, of
    // `every x in xs` one; with a key variable there are none.
    if (!lit.key) extra += lit.kind === 'SomeIn' ? 2 : 1;
    extra += declaredInTerm(lit.domain, names);
    if (lit.kind === 'Every') extra += declaredInBody(lit.body, names);
  } else if (lit.kind === 'Expr') {
    const term = lit.term;
    if (term.kind === 'Call' && term.target?.kind === 'builtin' && term.target.name === 'assign') {
      patternVars(term.args[0], names);
    }
    extra += declaredInTerm(term, names);
  } else if (lit.kind === 'And' || lit.kind === 'Or') {
    extra += declaredInBody(lit.left, names) + declaredInBody(lit.right, names);
  }
  for (const m of lit.with ?? []) {
    extra += declaredInTerm(m.target, names) + declaredInTerm(m.value, names);
  }
  return extra;
}

// The declared locals of one rule: its arguments, the names its body declares, and the internal
// locals OPA's rewrites bring. A set rule's key is a local of its own.
function declaredInRule(rule, isElse) {
  const names = new Set();
  let extra = 0;
  if (!isElse) for (const arg of rule.args ?? []) patternVars(arg, names);
  if (rule.kind === 'set' && rule.key?.kind === 'Var') extra += 1;
  extra += declaredInBody(rule.body, names);
  return names.size + extra;
}

function captureInTerm(term, assign) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Ref' && term.head.kind === 'Var' && term.head.name === 'data') {
    for (const seg of term.path) {
      captureInTerm(seg, assign);
      if (seg.kind === 'Call' || seg.kind === 'Template') assign(seg);
    }
    return;
  }
  switch (term.kind) {
    case 'Ref':
      captureInTerm(term.head, assign);
      term.path.forEach((seg) => captureInTerm(seg, assign));
      break;
    case 'Call':
      captureInTerm(term.fn, assign);
      term.args.forEach((arg) => captureInTerm(arg, assign));
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      term.items.forEach((item) => captureInTerm(item, assign));
      break;
    case 'ObjectTerm':
      for (const [k, v] of term.entries) { captureInTerm(k, assign); captureInTerm(v, assign); }
      break;
    case 'ArrayCompr':
    case 'SetCompr':
      captureInTerm(term.term, assign);
      captureInBody(term.body, assign);
      break;
    case 'ObjectCompr':
      captureInTerm(term.key, assign);
      captureInTerm(term.value, assign);
      captureInBody(term.body, assign);
      break;
    case 'Template':
      for (const part of term.parts) if (typeof part !== 'string') captureInTerm(part, assign);
      break;
    default:
      break;
  }
}

function captureInBody(body, assign) {
  for (const lit of body) {
    if (lit.kind === 'Expr') captureInTerm(lit.term, assign);
    else if (lit.kind === 'SomeIn') {
      captureInTerm(lit.key, assign);
      captureInTerm(lit.value, assign);
      captureInTerm(lit.domain, assign);
    } else if (lit.kind === 'Every') {
      captureInTerm(lit.key, assign);
      captureInTerm(lit.value, assign);
      captureInTerm(lit.domain, assign);
      captureInBody(lit.body, assign);
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      captureInBody(lit.left, assign);
      captureInBody(lit.right, assign);
    }
    for (const m of lit.with ?? []) {
      captureInTerm(m.target, assign);
      captureInTerm(m.value, assign);
    }
  }
}

/**
 * Assigns every call/template segment of a data ref its OPA capture name: declared locals of the whole
 * program first, then captures in rule order, body before head, a head ref's segments before its value.
 */
export function assignCaptures(modules) {
  captures = new Map();
  const rules = [];
  for (const mod of modules) {
    for (const rule of mod.rules) {
      for (let r = rule, isElse = false; r !== null && r !== undefined; r = r.else, isElse = true) {
        rules.push({ rule: r, head: rule, isElse });
      }
    }
  }
  let next = 0;
  for (const { rule, isElse } of rules) next += declaredInRule(rule, isElse);
  const assign = (seg) => {
    if (!captures.has(seg)) {
      captures.set(seg, `__local${next}__`);
      next += 1;
    }
  };
  for (const { rule, head } of rules) {
    captureInBody(rule.body, assign);
    for (const seg of head.ref.path) {
      captureInTerm(seg, assign);
      if (seg.kind === 'Call' || seg.kind === 'Template') assign(seg);
    }
    captureInTerm(rule.key, assign);
    captureInTerm(rule.value, assign);
    for (const arg of head.args ?? []) captureInTerm(arg, assign);
  }
  return captures;
}

/** The text OPA writes a term with (ast.Term String()): a scalar by value, a var by name, a ref by its path. */
export function termText(term) {
  const capture = captures.get(term);
  if (capture !== undefined) return capture;
  switch (term?.kind) {
    case 'Scalar':
      return textOf(term.value);
    case 'Var':
      return varText(term.name, term.text);
    case 'Ref':
      return refText(term);
    case 'Call':
      return callText(term);
    case 'ArrayTerm':
      return `[${term.items.map(termText).join(', ')}]`;
    case 'SetTerm':
      return term.items.length === 0 ? 'set()' : `{${term.items.map(termText).join(', ')}}`;
    case 'ObjectTerm':
      return `{${term.entries.map(([k, v]) => `${termText(k)}: ${termText(v)}`).join(', ')}}`;
    case 'ArrayCompr':
      return `[${termText(term.term)} | ${bodyText(term.body)}]`;
    case 'SetCompr':
      return `{${termText(term.term)} | ${bodyText(term.body)}}`;
    case 'ObjectCompr':
      return `{${termText(term.key)}: ${termText(term.value)} | ${bodyText(term.body)}}`;
    case 'Template':
      return term.parts.map((p) => (typeof p === 'string' ? p : `\${${termText(p)}}`)).join('');
    default:
      return term?.text ?? '';
  }
}

function literalText(lit) {
  switch (lit.kind) {
    case 'Expr':
      return termText(lit.term);
    case 'Some':
      return `some ${lit.vars.map((v) => varText(v.name, v.text)).join(', ')}`;
    case 'SomeIn':
    case 'Every': {
      const key = lit.key ? `${termText(lit.key)}, ` : '';
      const head = `${lit.kind === 'Every' ? 'every' : 'some'} ${key}${termText(lit.value)} in ${termText(lit.domain)}`;
      return lit.kind === 'Every' ? `${head} { ${bodyText(lit.body)} }` : head;
    }
    default:
      return lit.text ?? '';
  }
}

function bodyText(body) {
  return body.map(literalText).join('; ');
}

/** Adds every variable name `term` mentions to `out`, comprehension and every bodies included. */
export function collectTermVars(term, out) {
  if (!term || typeof term !== 'object') return;
  switch (term.kind) {
    case 'Var':
      out.add(term.name);
      break;
    case 'Ref':
      collectTermVars(term.head, out);
      for (const seg of term.path) collectTermVars(seg, out);
      break;
    case 'Call':
      collectTermVars(term.fn, out);
      for (const arg of term.args) collectTermVars(arg, out);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      for (const item of term.items) collectTermVars(item, out);
      break;
    case 'ObjectTerm':
      for (const [k, v] of term.entries) {
        collectTermVars(k, out);
        collectTermVars(v, out);
      }
      break;
    case 'ArrayCompr':
    case 'SetCompr':
      collectTermVars(term.term, out);
      collectBodyVars(term.body, out);
      break;
    case 'ObjectCompr':
      collectTermVars(term.key, out);
      collectTermVars(term.value, out);
      collectBodyVars(term.body, out);
      break;
    case 'Template':
      for (const part of term.parts) if (typeof part !== 'string') collectTermVars(part, out);
      break;
    default:
      break;
  }
}

/** Adds every variable name a body mentions to `out`. */
export function collectBodyVars(body, out) {
  for (const lit of body) collectLiteralVars(lit, out);
}

export function collectLiteralVars(lit, out) {
  switch (lit.kind) {
    case 'Expr':
      collectTermVars(lit.term, out);
      break;
    case 'Some':
      for (const v of lit.vars) out.add(v.name);
      break;
    case 'SomeIn':
      if (lit.key) collectTermVars(lit.key, out);
      collectTermVars(lit.value, out);
      collectTermVars(lit.domain, out);
      break;
    case 'Every':
      if (lit.key) collectTermVars(lit.key, out);
      collectTermVars(lit.value, out);
      collectTermVars(lit.domain, out);
      collectBodyVars(lit.body, out);
      break;
    case 'And':
    case 'Or':
      collectBodyVars(lit.left, out);
      collectBodyVars(lit.right, out);
      break;
    default:
      break;
  }
  for (const m of lit.with ?? []) {
    collectTermVars(m.target, out);
    collectTermVars(m.value, out);
  }
}

// Every data ref a term mentions, outermost first: a ref itself, then the refs in its segments.
export function walkTermRefs(term, visit) {
  if (!term || typeof term !== 'object') return;
  switch (term.kind) {
    case 'Ref':
      if (term.head.kind === 'Var' && term.head.name === 'data') visit(term);
      walkTermRefs(term.head, visit);
      for (const seg of term.path) walkTermRefs(seg, visit);
      break;
    case 'Call':
      walkTermRefs(term.fn, visit);
      for (const arg of term.args) walkTermRefs(arg, visit);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      for (const item of term.items) walkTermRefs(item, visit);
      break;
    case 'ObjectTerm':
      for (const [k, v] of term.entries) {
        walkTermRefs(k, visit);
        walkTermRefs(v, visit);
      }
      break;
    case 'ArrayCompr':
    case 'SetCompr':
      walkTermRefs(term.term, visit);
      walkBodyRefs(term.body, visit);
      break;
    case 'ObjectCompr':
      walkTermRefs(term.key, visit);
      walkTermRefs(term.value, visit);
      walkBodyRefs(term.body, visit);
      break;
    case 'Template':
      for (const part of term.parts) if (typeof part !== 'string') walkTermRefs(part, visit);
      break;
    default:
      break;
  }
}

export function walkLiteralRefs(lit, visit) {
  switch (lit.kind) {
    case 'Expr':
      walkTermRefs(lit.term, visit);
      break;
    case 'SomeIn':
      if (lit.key) walkTermRefs(lit.key, visit);
      walkTermRefs(lit.value, visit);
      walkTermRefs(lit.domain, visit);
      break;
    case 'Every':
      if (lit.key) walkTermRefs(lit.key, visit);
      walkTermRefs(lit.value, visit);
      walkTermRefs(lit.domain, visit);
      walkBodyRefs(lit.body, visit);
      break;
    case 'And':
    case 'Or':
      walkBodyRefs(lit.left, visit);
      walkBodyRefs(lit.right, visit);
      break;
    default:
      break;
  }
  for (const m of lit.with ?? []) {
    walkTermRefs(m.target, visit);
    walkTermRefs(m.value, visit);
  }
}

function walkBodyRefs(body, visit) {
  for (const lit of body) walkLiteralRefs(lit, visit);
}

