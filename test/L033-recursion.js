// L033-recursion: rules and functions that depend on themselves (DESIGN.md "Compile stages"). Every
// definition on a cycle is reported in rule-tree order; a cycle through a ref's variable term is only a
// possible one, and the error says what the variable would have to hold. Messages are OPA v1.23.0's.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const errorsOf = (modules) => {
  try {
    rego({ modules, query: 'x := 1' });
  } catch (error) {
    return error.errors.map((e) => `${e.code}: ${e.message}`);
  }
  return [];
};

test('a cycle of three, every rule on it reported', () => {
  assert.deepEqual(errorsOf(['package test\np := q\nq := r\nr := p']), [
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.r -> data.test.p',
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.r -> data.test.p -> data.test.q',
    'rego_recursion_error: rule data.test.r is recursive: data.test.r -> data.test.p -> data.test.q -> data.test.r',
  ]);
});

test('self and mutual recursion, functions included', () => {
  assert.deepEqual(errorsOf(['package test\np := p\nq := q']), [
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.p',
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.q',
  ]);
  assert.deepEqual(errorsOf(['package test\nf(x) := g(x)\ng(x) := f(x)']), [
    'rego_recursion_error: rule data.test.f is recursive: data.test.f -> data.test.g -> data.test.f',
    'rego_recursion_error: rule data.test.g is recursive: data.test.g -> data.test.f -> data.test.g',
  ]);
});

test('only the definitions on the cycle, an else clause its own', () => {
  assert.deepEqual(errorsOf(['package test\np := 1 if { q }\np := 2 if { r }\nq := p\nr := 3']), [
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.p',
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.p -> data.test.q',
  ]);
  assert.deepEqual(errorsOf(['package test\np := q if { input.x } else := q\nq := p']), [
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.p',
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.p',
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.p -> data.test.q',
  ]);
  assert.deepEqual(errorsOf(['package test\np := q\nq := r\nr := q']), [
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.r -> data.test.q',
    'rego_recursion_error: rule data.test.r is recursive: data.test.r -> data.test.q -> data.test.r',
  ]);
});

test('a variable segment makes the cycle only possible, and says what closes it', () => {
  assert.deepEqual(errorsOf(['package test\np := data.test[x]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] refers to data.test.p if x is "p")',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data[x][y]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data[x][y] refers to data.test.p if x is "test" and y is "p")',
  ]);
  assert.deepEqual(errorsOf(['package a.b\np := data[x][y][z]']), [
    'rego_recursion_error: rule data.a.b.p may be recursive: data.a.b.p -> data.a.b.p (data[x][y][z] could refer to data.a.b.p)',
  ]);
  assert.deepEqual(errorsOf(['package test\na := b\nb := data.test[x]']), [
    'rego_recursion_error: rule data.test.a may be recursive: data.test.a -> data.test.b -> data.test.a (data.test[x] in data.test.b refers to data.test.a if x is "a")',
    'rego_recursion_error: rule data.test.b may be recursive: data.test.b -> data.test.a -> data.test.b (data.test[x] refers to data.test.a if x is "a")',
  ]);
});

test('a variable the body proves narrows the ref, outright or not at all', () => {
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x = "q" }\nq := p']), [
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.p',
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.p -> data.test.q',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { some x in ["a", "b"] }']), []);
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x = ["a", "b"][_] }']), []);
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x in ["a", "b"] }']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] refers to data.test.p if x is "p")',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { some x in ["p", "q"] }\nq := 1']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] refers to data.test.p if x is "p" (x is one of ["p", "q"]))',
  ]);
});

test('where the variable gets its value is part of the cause', () => {
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x = input.y }']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] refers to data.test.p if x is "p" (x comes from input.y))',
  ]);
  assert.deepEqual(errorsOf(['package test\nf(x) := data.test[x]']), [
    'rego_recursion_error: rule data.test.f may be recursive: data.test.f -> data.test.f (data.test[x] refers to data.test.f if x is "f" (x is an argument of data.test.f))',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x := count([1]) }']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] could refer to data.test.p)',
  ]);
});

test('a call segment is a capture variable, numbered after the declared locals', () => {
  assert.deepEqual(errorsOf(['package test\np := data.test[concat("", ["p"])]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[__local0__] refers to data.test.p if __local0__ is "p" (__local0__ is computed by concat))',
  ]);
  assert.deepEqual(errorsOf(['package test\nf(a, b) := data.test[concat("", ["f"])] if { x := 1; some y in [1] }']), [
    'rego_recursion_error: rule data.test.f may be recursive: data.test.f -> data.test.f (data.test[__local6__] refers to data.test.f if __local6__ is "f" (__local6__ is computed by concat))',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data[concat("", ["test"])][concat("", ["p"])]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data[__local0__][__local1__] refers to data.test.p if __local0__ is "test" (__local0__ is computed by concat) and __local1__ is "p" (__local1__ is computed by concat))',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data.test[g("p")]\ng(x) := x']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[__local1__] refers to data.test.p if __local1__ is "p")',
  ]);
  assert.deepEqual(errorsOf(['package test\np := data.test[1 + 2]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[__local0__] could refer to data.test.p)',
  ]);
});

test('no cycle, no error', () => {
  assert.deepEqual(errorsOf(['package test\np := q\nq := 1']), []);
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x = "q" }\nq := 1']), []);
  assert.deepEqual(errorsOf(['package test\np := data.test[["p"]]']), []);
});

test('a declared local is named as written, and a locals refusal preempts', () => {
  assert.deepEqual(errorsOf(['package test\np := data.test[x] if { x := input.y }']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] refers to data.test.p if x is "p" (x comes from input.y))',
  ]);
  assert.deepEqual(errorsOf(['package test\np[x] := 1 if { some x in ["a"]; q }\nq := p']), [
    'rego_recursion_error: rule data.test.p[x] is recursive: data.test.p[x] -> data.test.q -> data.test.p[x]',
    'rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.p[x] -> data.test.q',
  ]);
  assert.deepEqual(errorsOf(['package test\nf(x) := f(x) if { x := 1 }']), [
    'rego_compile_error: arg x redeclared',
  ]);
});

test('capture numbering counts hoists and comprehension locals in stage order', () => {
  assert.deepEqual(errorsOf(['package test\nr if { some x in ["a", "b"] }\np := data.test[concat("", ["p"])]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[__local4__] refers to data.test.p if __local4__ is "p" (__local4__ is computed by concat))',
  ]);
  assert.deepEqual(errorsOf(['package test\nr := [v | v := 1]\np := data.test[concat("", ["p"])]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[__local1__] refers to data.test.p if __local1__ is "p" (__local1__ is computed by concat))',
  ]);
  assert.deepEqual(errorsOf(['package test\nr := lower(upper("p"))\np := data.test[concat("", ["p"])]']), [
    'rego_recursion_error: rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[__local2__] refers to data.test.p if __local2__ is "p" (__local2__ is computed by concat))',
  ]);
});

test('an unused declaration stands beside recursion, an unsafe var preempts it', () => {
  assert.deepEqual(errorsOf(['package test\np := p if { some y }']), [
    'rego_recursion_error: rule data.test.p is recursive: data.test.p -> data.test.p',
    'rego_compile_error: declared var y unused',
  ]);
  assert.equal(errorsOf(['package test\nq(x) := q if { z := [v | v := p] }'])
    .some((e) => e.startsWith('rego_recursion_error')), false);
});

test('an unused declaration stands beside a conflict or an undefined function, in location order', () => {
  assert.deepEqual(errorsOf(['package test\nq := 1 if { some y }\nr[x] := 1\nr := 2']), [
    'rego_compile_error: declared var y unused',
    'rego_type_error: conflicting rules data.test.r found',
  ]);
  assert.deepEqual(errorsOf(['package test\np := g("p")\nr := 1 if { every k, v in data.test { v > 0 } }']), [
    'rego_type_error: undefined function g',
    'rego_compile_error: declared var k unused',
  ]);
  assert.deepEqual(errorsOf(['package test\np if { x > 1; x := "q" }\np[x] := 2']), [
    'rego_compile_error: var x referenced above',
  ]);
});
