# Recover an XOR ring from scrambled DIMACS

The no-overlap control from [row-overlap contraction](AFFINE-OVERLAP.md)
has one equation x_i xor x_(i+1) xor x_(i+4) xor x_(i+10) = b_i
per position modulo n. Each variable has degree four, and no two supports
share enough variables for the earlier overlap pass. The new raw adapter
recognizes the family for n >= 31 without supplied variable order.

## Recover and verify the order

Connect two variables if they share a four-variable support. On the target
family the graph is a circulant with step set D = ±{1,3,4,6,9,10}, since
these are the nonzero offset differences. Before any neighborhood
intersections, stop if the graph exceeds degree 12. For an edge (u,v),
let T(u,v) be its common-neighbor count. For every shared neighbor w,
record the unordered pair (T(u,w), T(v,w)). On the target graph:

| Absolute step | T | Pairs when T=4 (each listed pair occurs twice) |
|---:|---:|---|
| 1 | 4 | (4,4), (4,6) |
| 3 | 6 | |
| 4 | 4 | (4,5), (4,6) |
| 6 | 5 | |
| 9 | 4 | (4,4), (5,6) |
| 10 | 4 | (4,4), (4,5) |

These counts follow by checking s in D with s-d in D for edge
(0,d). The tests on signed offsets cannot acquire modular aliases:
the unmatched difference s-d-t has absolute value at most 30.
The first row of the table uniquely identifies the step-one edges,
even after renaming. The recognizer requires one cycle through all
variables, tries the two directions, and checks equality of the entire
reconstructed support-key set to the input set. An accidental local
signature match is not sufficient for acceptance.

## Solve in a ten-bit window

Keep ten affine forms in the first ten bits; propagate the next form
using x_(i+10) = b_i xor x_i xor x_(i+1) xor x_(i+4). After n
steps identify the last ten forms with the initial ten bits. Any
satisfying seed reconstructs an assignment; if the wrap equations
are inconsistent, no cyclic assignment exists. This performs n
constant-width recurrence steps and solves a system of size ten.

Isomorphism certification by the fixed-degree local rule and the
recurrence are linear in normalized input size with expected-time
hashing in the Python prototype. The raw parser and affine extraction
are separate stages. No generic graph-isomorphism, raw instruction
count, or 2n+10 result follows.

## Reproduce

```sh
python3 research/sparse-exclusions/check_affine_cycle.py
```

The regression compares 192 RHS cases with exhaustive small ordered
images. It also tests 20 scrambled raw instances through the existing
raw decision entry point, checks returned witnesses against the
normalized equations, and rejects five near misses as nonmembers.
With two adjacent flipped RHS bits, n=31 is UNSAT but n=257 is SAT.
The wrap matrices have ranks 4 and 9 respectively (nullities 6 and 1).
Both RHS vectors have even parity, so that simpler test cannot decide
this family uniformly. The largest tested scrambled case has 1,031
equations and 162,543 ASCII bytes.
