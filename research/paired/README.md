# Paired parity constraints in a charged scan

[Encoding and scalar machine](../word/MODEL.md) · [607 slots](listing.txt) ·
[Python](solver.py) · [C++17](solver.cpp) · [Lean 4](Ring.lean) ·
[ledger](bench.csv)

A deterministic solver for all valid CNFs recognizes the following family
during the first scan. For g links in this family, the cost to decide
either outcome is at most **2n + 8 − 23g**. Here n is the total binary
input length in bytes. The first scan uses 39 registers and no work
memory. All other inputs have an exact continuation whose worst case is
still exponential. No prior recognition, decomposition or conversion is
supplied to the machine.

## The formula

For i from 0 to g−1, let wᵢ have name 2i+1 and zᵢ have name 2i+2.
Choose any even positive name pᵢ, with repetitions and aliases allowed,
and two independent bits aᵢ, bᵢ. Write the following pair in order,
using z₀ for z_g.

    wᵢ XOR zᵢ     XOR pᵢ = aᵢ
    wᵢ XOR zᵢ₊₁  XOR pᵢ = bᵢ

Each equation is encoded as four ordinary three-literal clauses in the
order of forbidden assignments. In the positions w, z, p use negativity
bits u, v, 1 XOR u XOR v XOR rhs as (u,v) runs through 00,01,10,11.
That clause forbids exactly the stated tuple. The reasoning still works
if two positions refer to one name, since inconsistent tuples can never
occur. The empty instance is accepted too.

Eliminating wᵢ leaves the condition zᵢ XOR zᵢ₊₁ = aᵢ XOR bᵢ. When it
holds, the equations agree on a choice of wᵢ. When it fails, either
choice violates one equation. The shared parameter disappears even if
it occurs at arbitrarily distant links. This is the rank-one difference
case of [minimum-loss projection](../walsh/README.md). XOR over the
cycle cancels the endpoints. Thus an odd XOR of right sides proves
UNSAT. With even XOR, choose z₀ false, propagate around the cycle,
set any remaining even names false and then set the odd names separately
by the first equation at each link. This proves SAT and completeness.
The Lean theorem `correct` constructs a witness using suffix parities
and proves the converse for the actual list of ordinary clauses.

For g=s² a useful test takes pᵢ=z_(i+s mod g). Contracting each wᵢ
onto zᵢ gives an s by s grid as a subgraph of the resulting graph.
The input class therefore has unbounded primal treewidth. The cancellation
uses the order and the shared parameters, without assuming treewidth.

## Recognition and cost

[The fixed program](program.py) holds the expected positive w code,
starting at 2 and adding 4 per link. It computes the expected z names.
The second equation can return to name 2 only if the eighth clause
ends the input. Each row checks the first two signed codes, the sign
and identity of the parameter, and a zero delimiter. At the first
parameter, bit 1 of its first word must be zero, since its name must
be even. The first-row sign of each quartet is the complement of the
right side. The total parity of all 2g such complements is the required
parity. The Python pass tracks their sum and C++ tracks its low bit.

On a long wire, read the payload, compare each low 31-bit chunk by
subtraction and masking, and shift the expected code down. The word
width is at least 64. Subtraction modulo the machine word preserves the
comparison modulo 2³¹. Check that no expected high bits remain.
Canonical input guarantees no alternate representations. For a long
parameter keep the first payload word and a pointer to the remaining
words. Reread these words at each subsequent occurrence and check exact
equality, including every continuation flag. This avoids treating an
arbitrary name as a constant-time operand. A mismatching continuation
flag stops before any next reference read. All expected indices and
counters are O(n), as every processed link consumes at least 32 words.

| Compact work per link | Instructions |
|---|---:|
| Initial code offsets | 3 |
| Eight tests for end of file at row starts | 16 |
| Two wire reads, advances and comparisons per row | 64 |
| Second endpoint adjustment, wrap test, updated negative endpoint | 4 |
| Parameter checks including the two sign accumulations | 13 + 11 + 6·5 |
| Eight clause terminators | 24 |
| End-of-link test and continuation | 4 |
| Total | 169 |

The last link saves two instructions. On wrapping, the move and jump
replace the comparison and branch. Setup costs four, final length and
parity checks cost four, and output and halt cost two. Thus the total
for nonempty compact input is 169g+8. Empty input costs six.

Let k denote long wire occurrences and d their total payload length.
Let h count links with an extended parameter and m the total length of
one such payload per link. A wire of length l adds 4+8l instructions.
For a parameter of length l the first occurrence adds 4l−1 and the
other seven add 8l−3 each. Escape markers replace ordinary codes.

    n = 4(32g + d + 8m)
    T = 169g + 4k + 8d + 60m − 22h + 8

Since k ≤ 16g this gives T+23g ≤ 2n+8. The Lean theorem `directBound`
checks this arithmetic from the ledger. Connecting instruction paths
and encoded bytes to the abstract counts and formula is a written
argument with finite checks.

A mismatch restarts the [shared continuation](../word/README.md#general-continuation)
on the original valid bytes. No previous checks are trusted. At a row
boundary an end test prevents a read past EOF. Within a row any
premature zero fails a required literal check before proceeding, and
a valid literal always has a following word. The reference read for a
repeated parameter is charged too. A coarse bound on the attempted
pass is 128+40t for t=n/4. Between advances of the primary pointer
there is at most one reference read and one fixed stretch of control
through a code check or loop body. Even a full parameter head, sign
update, delimiter and transition to another link fit 40 each per
advance. Add the continuation's 47+509t+(15t+16)N with N visited nodes.
Space including the continuation is at most 26n+15 work words plus
fixed registers. All loops advance within a finite input or a finite
search tree. The bound for the first family does not include a free
fallback or a promise that the caller sorted the file.

## Reproduce

~~~sh
python3 -m research.paired.verify | diff -u research/paired/verify.txt -
python3 -m research.paired.program | diff -u research/paired/listing.txt -
python3 -m research.paired.check | diff -u research/paired/check.txt -
python3 -m research.paired.check --quick --sanitize | diff -u research/paired/sanitize.txt -
python3 -m research.paired.bench | diff -u research/paired/bench.csv -
python3 -m research.paired.solver < instance.bin
g++ -std=c++17 -O3 research/paired/solver.cpp -o /tmp/paired
/tmp/paired < instance.bin
~~~

The [full test](check.txt) compared 37,279 valid records, 12 invalid
adapter cases and 10 additional high-ordinal fixtures. Ordinary runs
covered 567 of 607 positions. The fixtures reset only the ordinal
for local comparison tests and exercise the remaining positions.
They are excluded from end-to-end coverage. All 20 public theorems
passed the [dependency audit](verify.txt) without axioms.

On both 256 by 256 grid cases the charged listing executed 11,075,592
instructions on 8,388,608 bytes. The budget was 16,777,226. Permuting
two final clauses of the small grid preserves the decision but sends
this ordering-specific program to the continuation. These controls
are in the same [benchmark](bench.csv).
