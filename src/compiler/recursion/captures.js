// Capture numbering for L033-recursion: the `__localN__` name OPA rewrites a call or template segment
// of a data ref into, simulated in OPA's local-generator stage order.

// OPA rewrites a call or template segment of a data ref into a capture variable `__localN__`, numbered
// after every declared local of the program; the recursion cause quotes that name, not the call. The
// map from segment term to capture name is set for one compile by `assignCaptures`.
let captures = new Map();

export function captureText(term) {
  return captures.get(term);
}

// The capture numbering simulates OPA's local variable generator in stage order: head ref segments
// rewritten to vars, then every declared local of the program (arguments, `:=`/`some`/`some-in`/
// `every` declarations and their internal locals, comprehension declarations),
// then the expression-term hoists rule by rule, head before body. A call or template segment of a data
// ref is named at its hoist; every other hoist only advances the counter.
let nextLocal = 0;

function generate(term) {
  if (term !== null && term !== undefined && !captures.has(term)) {
    captures.set(term, `__local${nextLocal}__`);
  }
  nextLocal += 1;
}

const isHoistedVar = (term) => term?.kind === 'Var' && /^__local_r\d+__$/.test(term.name);

// The term a safety-hoisted head term stands in the body as (`__local_rN__ = <term>`), or null.
function hoistedTerm(lit) {
  if (lit.kind !== 'Expr' || lit.term.kind !== 'Call') return null;
  if (lit.term.target?.kind !== 'builtin' || !['eq', 'assign'].includes(lit.term.target.name)) return null;
  const [a, b] = lit.term.args;
  if (isHoistedVar(a)) return b;
  if (isHoistedVar(b)) return a;
  return null;
}

// Declared locals inside comprehensions in a term.
function nestedDeclared(term) {
  if (!term || typeof term !== 'object') return 0;
  let count = 0;
  const walk = (t) => { count += nestedDeclared(t); };
  switch (term.kind) {
    case 'ArrayCompr':
    case 'SetCompr':
      walk(term.term);
      count += declaredInBody(term.body);
      break;
    case 'ObjectCompr':
      walk(term.key);
      walk(term.value);
      count += declaredInBody(term.body);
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
  return count;
}

// The variables a pattern declares: every var outside a comprehension, wildcards included.
function patternDeclared(term) {
  if (!term || typeof term !== 'object') return 0;
  let count = nestedDeclared(term);
  const walk = (t) => {
    if (!t || typeof t !== 'object') return;
    switch (t.kind) {
      case 'Var':
        count += 1;
        break;
      case 'Ref':
        walk(t.head);
        t.path.forEach(walk);
        break;
      case 'Call':
        t.args.forEach(walk);
        break;
      case 'ArrayTerm':
      case 'SetTerm':
        t.items.forEach(walk);
        break;
      case 'ObjectTerm':
        for (const [k, v] of t.entries) { walk(k); walk(v); }
        break;
      case 'Template':
        for (const part of t.parts) if (typeof part !== 'string') walk(part);
        break;
      default:
        break;
    }
  };
  walk(term);
  return count;
}

function declaredInBody(body) {
  let count = 0;
  for (const lit of body) {
    const hoisted = hoistedTerm(lit);
    if (hoisted !== null) {
      count += nestedDeclared(hoisted);
    } else if (lit.kind === 'Some') {
      count += lit.vars.length;
    } else if (lit.kind === 'SomeIn') {
      // A value-only `some x in xs` brings a dummy key local, itself declared as an output.
      count += lit.key ? patternDeclared(lit.key) : 2;
      count += patternDeclared(lit.value) + nestedDeclared(lit.domain);
    } else if (lit.kind === 'Every') {
      count += lit.key ? patternDeclared(lit.key) : 1;
      count += patternDeclared(lit.value) + nestedDeclared(lit.domain) + declaredInBody(lit.body);
    } else if (lit.kind === 'Expr') {
      const term = lit.term;
      if (term.kind === 'Call' && term.target?.kind === 'builtin' && term.target.name === 'assign') {
        count += patternDeclared(term.args[0]) + nestedDeclared(term.args[1]);
      } else {
        count += nestedDeclared(term);
      }
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      count += declaredInBody(lit.left) + declaredInBody(lit.right);
    }
    for (const m of lit.with ?? []) count += nestedDeclared(m.target) + nestedDeclared(m.value);
  }
  return count;
}

function declaredInRule(rule, head, isElse) {
  let count = declaredInBody(rule.body) + nestedDeclared(rule.value);
  if (!isElse) {
    for (const arg of head.args ?? []) count += patternDeclared(arg);
    count += nestedDeclared(head.key);
    for (const seg of head.ref.path) count += nestedDeclared(seg);
  }
  return count;
}

// Whether expanding a term leaves a composite subject a ref must hoist into a local.
function expandTerm(term, captureSeg = false) {
  if (!term || typeof term !== 'object') return false;
  switch (term.kind) {
    case 'Call':
      for (const arg of term.args) expandTerm(arg);
      generate(captureSeg ? term : null);
      return false;
    case 'Template':
      if (captureSeg) generate(term);
      return false;
    case 'Ref': {
      const subjectComposite = expandTerm(term.head);
      const isData = term.head.kind === 'Var' && term.head.name === 'data';
      for (const seg of term.path) {
        expandTerm(seg, isData && (seg.kind === 'Call' || seg.kind === 'Template'));
      }
      if (subjectComposite) generate(null);
      return false;
    }
    default:
      return expandComposite(term);
  }
}

function expandComposite(term) {
  switch (term.kind) {
    case 'ArrayTerm':
    case 'SetTerm':
      term.items.forEach((item) => expandTerm(item));
      return true;
    case 'ObjectTerm':
      for (const [k, v] of term.entries) { expandTerm(k); expandTerm(v); }
      return true;
    case 'ArrayCompr':
    case 'SetCompr':
      expandTerm(term.term);
      expandBody(term.body);
      return true;
    case 'ObjectCompr':
      expandTerm(term.key);
      expandTerm(term.value);
      expandBody(term.body);
      return true;
    default:
      return false;
  }
}

function expandBody(body) {
  for (const lit of body) {
    for (const m of lit.with ?? []) expandTerm(m.value);
    if (hoistedTerm(lit) !== null) continue;
    if (lit.kind === 'Expr') {
      const term = lit.term;
      if (term.kind === 'Call') {
        for (const arg of term.args) expandTerm(arg);
      } else {
        expandTerm(term);
      }
    } else if (lit.kind === 'SomeIn') {
      expandTerm(lit.value);
      if (lit.key) expandTerm(lit.key);
      // The domain is read as `domain[key]`: a composite domain hoists into a local.
      if (expandTerm(lit.domain)) generate(null);
    } else if (lit.kind === 'Every') {
      generate(null);
      expandTerm(lit.domain);
      expandBody(lit.body);
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      expandBody(lit.left);
      expandBody(lit.right);
    }
  }
}

/**
 * Assigns every call/template segment of a data ref its OPA capture name, simulating the local
 * variable generator's stage order (see above).
 */
function ruleList(modules) {
  const rules = [];
  for (const mod of modules) {
    for (const rule of mod.rules) {
      for (let r = rule, isElse = false; r !== null && r !== undefined; r = r.else, isElse = true) {
        rules.push({ rule: r, head: rule, isElse });
      }
    }
  }
  return rules;
}

export function assignCaptures(modules) {
  captures = new Map();
  nextLocal = 0;
  const rules = ruleList(modules);
  // Head ref segments that are neither scalar nor var are rewritten to generated vars first.
  for (const { head, isElse } of rules) {
    if (isElse) continue;
    for (const seg of head.ref.path) {
      if (seg.kind !== 'Scalar' && (seg.kind !== 'Var' || isHoistedVar(seg))) nextLocal += 1;
    }
  }
  for (const { rule, head, isElse } of rules) nextLocal += declaredInRule(rule, head, isElse);
  for (const entry of rules) expandRule(entry);
  return captures;
}

function expandRule({ rule, head, isElse }) {
    if (!isElse) {
      for (const arg of head.args ?? []) expandTerm(arg);
      if (head.key && !isHoistedVar(head.key)) expandTerm(head.key);
    }
    // A hoisted head term expands with the head, before the body.
    for (const lit of rule.body) {
      const hoisted = hoistedTerm(lit);
      if (hoisted !== null) expandTerm(hoisted);
    }
    if (rule.value && !isHoistedVar(rule.value)) expandTerm(rule.value);
    expandBody(rule.body);
}

