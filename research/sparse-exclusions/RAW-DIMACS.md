# Discovering the Boolean residual in raw DIMACS

Historical first-round results below. The [affine follow-up](AFFINE-CORE.md) now decides the stalled parity controls.

This prototype parses the repository's [ASCII DIMACS profile](../../MODEL.md)
and discovers tables with singleton Boolean blocks. It does not require hidden
block labels or preordered variables, clauses or tuples. For each non-tautological
clause there is exactly one assignment on its distinct support falsifying it.
Group identical supports and union these assignments. This operation preserves
the truth of the input on every assignment; duplicate rows do not change it.
Tautologies are discarded only after their literals and the header have been
validated. Sparse long name tokens use textual comparison and interning, not
conversion to a large integer or allocation proportional to the header maximum.

The adapter then runs [leaf-fiber projection and 2-SAT](LEAF-CORE.md), then the
existing refined peel/forest method if needed. Unsupported residuals return
UNKNOWN. This is a recognized restricted family from raw DIMACS, not a general
decision algorithm. Python materializes and splits the input, sorts supports,
and uses hash tables: this experiment makes no deterministic worst-case
RAM or 2n+10 instruction claim.

## New controls

From the repository root, run
`python3 research/sparse-exclusions/dimacs_core.py`. Seed 20261218. All
4,096 generated raw cases matched their independent original-clause oracle
after normalization; the partial solver decided 3,550 of them correctly.
Eight malformed inputs were rejected.

The lifted cycle clauses are shuffled, use names with over 1,024 digits, and
include repeated rows and a tautology. Group IDs are absent. The profile is
(blocks, factors, incidences, distinct rows).

| Case | Raw bytes | Normalized profile | Residual profile | Outcome |
| --- | ---: | --- | --- | --- |
| Even cycle of 32 | 6,400,477 | 160 / 32 / 192 / 1,024 | 32 / 32 / 64 / 64 | SAT |
| Odd cycle of 33 | 6,597,924 | 165 / 33 / 198 / 1,056 | 33 / 33 / 66 / 66 | UNSAT |
| Same odd cycle, one lifted row omitted | 6,591,764 | 165 / 33 / 198 / 1,055 | 33 / 33 / 66 / 65 | SAT |

The omitted row leaves one extension for the matching equal endpoint pair.
The other 32 inequalities force equality there; an alternating assignment
along that path, with the permitted endpoint pair, witnesses SAT. This
distinguishes complete fibers from near-complete ones after raw normalization.
The very long names are stress fixtures, not padding credited to a time bound.

## A scalable stalled family with both outcomes

For n >= 6 divisible by 3, take the cyclic XOR equations
x[i] xor x[i+1] xor x[i+2] = b[i], with four forbidden rows per equation.
The all-zero right-hand side is SAT. The right-hand side with a single 1
is UNSAT: XORing the equations starting in each residue class modulo 3
produces the same left-hand side, containing every variable exactly once,
and one right-hand-side total disagrees. Both have incidence degree three,
arity three, and one excluded value per coordinate fiber. None of the
current reductions applies; both therefore remain UNKNOWN. Checks cover
n = 6, 12, and 96; the two smaller sizes were also checked by brute force.
The same structural outcome is deliberately **not** treated as the same
satisfiability outcome.

Next: recognize exact local affine tables and close this stalled family,
charging recognition separately. For general affine systems, do not assume
that elimination maintains sparsity.
