# Reduce high-occurrence affine rows by their overlaps

The [column graph pass](AFFINE-COMPONENTS.md) cannot eliminate a variable
with four occurrences. This prototype uses a different graph, based on
overlap between rows rather than on variable occurrence counts.

For each ternary or quaternary equation, index the signatures formed
by deleting one variable from its support. Link each row sharing a
signature to the first row with that signature. Linking to one row, not
all pairs, preserves connectivity. Keep one root equation per component
and replace the other rows with the XORs along a spanning tree. The row
differences have at most two variables. Roots plus edge differences
imply each original row along its tree path, so this is an equivalent
system, not just a set of necessary constraints.

Solve and contract the binary XORs as signed edges: fix units with a
dummy zero vertex; in any other component choose a free representative
and express each variable as that representative XOR a constant.
Inconsistent edge cycles are immediate contradictions. Substitute into
the remaining wide rows, canceling duplicate representatives. The
returned labels are enough to lift satisfying assignments. Rows wider
than four are not indexed but still undergo substitution.

For fixed arity, signature generation and both graph traversals use
work linear in normalized rows and incidences with expected-time hash
lookups in this implementation. The general residual need not be
small, and no raw-byte or exact instruction bound is claimed. This is
an independent research prototype, not enabled in the default adapter.

## High-occurrence raw controls

Use a circular sequence of n variables with the n equations
x_i xor x_(i+1) xor x_(i+2) xor x_(i+3) = b_i. Each column occurs four
times. For the tested n, adjacent rows overlap in three variables,
so their signatures make one row component. Adjacent differences
connect x_i and x_(i+4). For n >= 17 there are no extra overlap edges
between nonadjacent rows. The spanning tree removes one difference
edge from the cycle of rows; removing that edge from a variable
component's cycle does not disconnect it. The binary graph therefore
has gcd(n,4) components. There is just one four-term root row to
substitute into. For odd n the four representatives cancel; for n a
multiple of four they remain distinct. The zero RHS is satisfiable;
flipping just one RHS is impossible since the XOR of all left sides is
zero.

The 1,024-row input has 161,199 ASCII bytes and leaves one equation
after this pass, for both SAT and UNSAT variants. The 257-row SAT case
leaves none. The test shuffles names, clauses and literals in both
variants, checks the old pass leaves n equations, and compares against
the existing affine solver. An offset control using {0,1,4,10} on 257
variables also has degree four, but its pairwise nonzero differences
are distinct; two different supports intersect in at most one
variable. Neither graph strategy reduces that case.

```sh
python3 research/sparse-exclusions/check_affine_overlap.py
```

The seeded test checks exact equivalence on all 262,144 assignments
of 4,096 generated systems, including inconsistent signed edges,
units, repeated supports, and rows outside the signature width cap.

The no-overlap circulant control is now handled by [cycle recovery and fixed-state solving](AFFINE-CYCLE.md), a separate certified recognizer.
