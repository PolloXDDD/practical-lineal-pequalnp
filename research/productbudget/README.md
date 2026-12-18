# A charged pass for four choices per group

For every g ≥ 1, write g positive clauses on successive groups of four
names. Follow them by any subset of the 4^g exclusions in lexicographic
order. Each exclusion contains one negative literal from each group in
group order. This pass decides every such stream in **at most 2n+10
scalar instructions and linear work space**, with n the total number
of bytes in the [word model](../word/MODEL.md). Group counts and encoded
names are unbounded. A single omitted exclusion always gives SAT.

The pass also recognizes shorter exclusion lists with repetitions and
permutations, and arbitrary trailing clauses following a complete ordered
cover. An unrecognized stream goes through the repository's exact search.
That continuation has exponential worst-case time. This is a restricted
direct bound, leaving the general SAT target open.

## Why bytes certify a missing tuple

Each name occurs in exactly one quarter of the complete list. If P bytes
encode the positive groups, a complete tail must take (P/4-g+4)·4^g
bytes. The identity handles changes in the encoded length of a name.
A shorter tail needs only local checks that each row is an exclusion.
At or above this threshold a base-four counter compares the explicit rows
with the complete list. The implementation never builds 4^g, allocates
that many entries or enumerates absent rows after a mismatch.

The [instruction ledger](LEDGER.md) gives the proof, branch costs,
word-width arguments and space bounds. [Budget.lean](Budget.lean)
checks the compact branch's arithmetic inequalities. All seven theorem
audits are [axiom-free](lean.txt). The translation from the listing to
those charge expressions, the extended-name analysis and implementation
equivalence remain hand proofs.

For the [degree-seven example](../quartic/README.md), the same clauses
take 5,200 bytes in this binary representation, compared with 4,092 in
the separate ASCII file. The charged count refers to the binary bytes
only. The [ordinary CNF criterion](../productlean/README.md) uses
zero-based names in its uniform generator. Adding one to every name is
a bijection onto the positive identifiers used here.

## Implementation agreement

The [Python kernel](solver.py) and [C++17 kernel](solver.cpp) advance
one canonical code at a time while the [machine listing](listing.txt)
compares each constituent word. Their invariant at a positive group
boundary is the same byte offset and count of completed groups. Each
kernel accepts exactly the next four required codes and terminator or
enters the tail check. An outsize code can return mismatch immediately
because all expected names fit within the input-size bound. Code 1 as
an internal mismatch cannot equal any required code or terminator.
On a short tail, all three tests require precisely the offsets 0, 2, 4
or 6 from each negative base. On a complete tail, the kernels use a
byte vector of digits d where the machine maintains codes 8j+3+2d.
The carry rule preserves the invariant after every matching row. A
mismatch restarts exact search on the original input in all three.
The native implementation covers streams representable in host memory.
Both command-line adapters validate input separately.

## Reproduction

Run at the repository root with Python 3.10+, a C++17 compiler and the
repository's Lean version.

```sh
python3 -m research.productbudget.check
python3 -m research.productbudget.check --quick --sanitize
python3 -m research.productbudget.bench
python3 -m research.productbudget.program
lean research/productbudget/Budget.lean
```

The [full check](check.txt) compares decisions and branches on 98,905
cases with exhaustive assignment evaluation. It includes every subset
for one and two groups and every stream over six names through five
encoded words. It also compares 277 larger or family-specific cases
using the constructive criterion, including all 256 single omissions at
g = 4, and tests rejection of twelve invalid inputs in the native adapter.
The [sanitizer run](sanitize.txt) uses a reduced domain. The 66 extra
ordinal fixtures modify initial conditions to exercise long encodings
and tape carries without the enormous prefixes. They are local tests.

| Groups | Exclusions | Bytes | Decision | Charged steps | Budget |
| ---: | ---: | ---: | --- | ---: | ---: |
| 1 | 1 | 28 | SAT | 66 | 66 |
| 4 | 255 | 5,180 | SAT | 9,832 | 10,370 |
| 4 | 256 | 5,200 | UNSAT | 6,636 | 10,410 |
| 8 | 65,536 | 2,359,456 | UNSAT | 3,386,383 | 4,718,922 |
| 100,000 | 2 | 2,800,008 | SAT | 4,600,026 | 5,600,026 |

The [scaling data](bench.csv) count machine instructions. Complete compact lists use fewer steps per literal
than short lists because matching a known value takes fewer operations
than validating a choice among four. This explains the drop when the
last missing row is added.

A useful next objective is to handle coverage with repetitions and
arbitrary order at or above the byte threshold. The count alone is
insufficient, as shown by the repeated singleton in the ledger. Any
bitmap approach must pay for initialization, positional indexing and
duplicate handling.
