# Can several signed variables share one value?

**Candidate, 2026-12-12.** Try to replace all values on a nonempty block
by a chosen bit pattern or its complement, leaving outside values unchanged.
The two uniform settings share one representative in the reduced formula.
They need not preserve every model. If both changes spoil an existing
model, each must spoil a clause that held before. Every external literal
of those two clauses was false. Each clause also had a true internal
literal before the change. These requirements define a partial assignment
for another branch. Discard incompatible pairs and subsumed branches.

## Hypotheses to test

* B1. Two uniform settings always suffice. This already fails for
  `(x ∨ y) ∧ (¬x ∨ ¬y)` and the all-false pattern. Preserve this case as
  a negative control and prove the corrected two-clause condition.
* B2. An attractive block can always be found. Try wide and short clauses,
  random instances, implication gadgets and minimally inconsistent cores.
  Prove or refute any bound on the number of fallback splits. A scoring
  rule only chooses a sound operation and cannot itself give correctness.
* B3. Avoid storing a full residual formula at each level. Rebuild a flat
  substitution by reversing the current list of assignments and mergers,
  retaining only an index at each branching level. Check the worst-case
  storage and recomputation costs.
* B4. Try stronger conditional identifications after evaluating exceptions.
  Investigate which proofs about unsuccessful identifications can be
  reused across branches without a superlinear cache.

This investigation uses the shared parser and the [fixed costs](../../MODEL.md).
The target bound is already excluded on the scalar machine. The algorithmic
question is whether the dimension reduction can be made strong enough to
give an unconditional polynomial time bound. No priority claim is made.

## Results

[SignedProjection](../../formal/SignedProjection.lean) proves that a
simultaneous signed renaming can be tried together with at most one
exception per changed occurrence. An original model whose image fails
must satisfy a changed occurrence of some lost clause while falsifying
the images of every literal there. These conditions supply the exception
pins. The branch count is linear in occurrences, with no bound yet on
the total cost of recursive use.

[PairRepair](../../formal/PairRepair.lean) proves the exact clause test
for flipping two selected names at once relative to a given assignment.
A clause with no hits needs a selected name. A sole supporting name that
is flipped requires the other name to occur. A clause supported only by
the two selected names fails if both are flipped. Remove tautologies
first. Repeated occurrences of one sign are allowed. Equal chosen names
flip once under the stated set-based definition.
