# L033-recursion

The `recursion` compile stage: every rule definition on a cycle of the dependency graph is reported
with `rego_recursion_error`, as OPA v1.23.0's `checkRecursion` reports it.

The graph has a node per rule definition, an else clause a node of its own, and an edge from a rule to
every rule a data ref in its head or body may select — a ref at or above a rule set selects the rules
under it, a ref past a rule reads from its value, and a variable segment matches any one segment. A
variable segment the body proves finite constant values for ahead of the ref (`x = "q"`,
`some x in ["p", "q"]`, `x = ["p", "q"][_]`) narrows the ref to those values; a plain `x in [...]`
does not, as in OPA.

Errors come in source order (modules in file-name order, then definitions as written, an else clause
after its rule), one per definition on a cycle, the cycle written from that definition. A cycle that
passes through a ref's variable term is reported as `may be recursive` unless an outright cycle also
exists, and the error appends the cause: the ref, the rule it may select, and the values its terms
would need — with where a variable gets its value when that is known (`x is one of ["p", "q"]`,
`x comes from input.y`, `x is computed by lower`, `x is an argument of data.test.f`). Past two
conditions, or when a condition cannot hold as stated (a collection that does not hold the value, a
builtin whose result type rules it out), the cause only names the ref: `could refer to`. A call or
template segment of a data ref is quoted by the capture variable OPA rewrites it into, `__localN__`
numbered after the program's declared locals, with `__localN__ is computed by concat` for a builtin.
A constant
segment folds to the value it holds, so `data.test[["p"][0]]` selects `data.test.p` outright and
`data.test[["p"]]` selects nothing.

The seed's modules stage already reports the first cycle of fewer than three rule sets, without the
narrowing. A stage-error review stands this stage's full list in place of that one error, so short and
long cycles are reported the same way, and lets the compile go on when the narrowing leaves no cycle
at all; any other modules failure stands.

An unused declared variable is recoverable in OPA, so it stands beside the recursion errors in location
order; an earlier stage's other errors (an unsafe variable, a conflict, an undefined function) preempt
recursion, as OPA's stage order has it. The seed's modules stage stops at a conflict or an undefined
function before locals are rewritten, so that refusal is reviewed the same way: a misused local, or an
unused one beside the conflict or undefined function in location order, is reported instead.
