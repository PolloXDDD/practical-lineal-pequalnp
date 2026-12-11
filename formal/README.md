# Lean 4 verification of the reference search

Use the pinned Lean 4 toolchain in this directory. The proofs import only the
standard `Init` environment and local files. No external solver is involved.

```sh
cd formal
lean -o Search.olean Search.lean
```

Run the commands in order. Lean checks the proofs, and the final
`#print axioms` reports on the main theorems should each say
`does not depend on any axioms`. Generated object files are ignored.

## Search.lean

A literal is a pair of a natural-number identifier and a Boolean sign.
A clause is a finite list of literals and a CNF is a finite list of clauses.
An assignment is a total function from identifiers to Booleans. An occurrence
is satisfied by equality of the assigned Boolean and its sign. A clause must
contain some satisfied literal, and all the clauses of a formula must hold.
This covers the empty CNF, empty clauses, repetitions and tautologies.

For every CNF `f` and every `k` with all identifiers in `[0,k)`,
`decideCNF_correct` and `decideCNF_unsat` prove both answers equivalent to
their semantic definitions. No density, order, width or occurrence bound
besides finiteness and the explicit identifier range is assumed.
The key invariant is agreement of all completions on indices below the
current depth. An undecided prefix has slots remaining, and its completions
partition by the next bit. Structural recursion decreases the remaining slot
count at every descent. Clauses and formulas are scanned by list recursion.
False branches come first. A successful false branch skips the true branch.
A scan stops on a true literal or a conflicting clause at its respective level.

The definitions also accumulate search nodes, inspected clauses, inspected
literals and false-to-true flips. They describe mathematical events in this
algorithm, not Lean runtime, bit costs or CPU instruction counts. A functional
assignment update models overwriting one slot, without assuming that Lean's
function closures are constant-time arrays. This formalization starts at the
CNF data type. It does not assert a verified parser, a verified compiler
translation, linear-time SAT or a result on P versus NP.
