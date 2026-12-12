# A charged packed scan before exact SAT search

**Result on valid ASCII [DIMACS](../../MODEL.md#byte-encoding) files.**
A fixed program decides every valid input. On the SIMD RAM defined below,
it fits **2n + 10** in either of these cases, where n counts all input bytes.

* **SAT, n ≥ 319.** A satisfying assignment exists that gives the same
  value to all names other than 1, 2, 3 and 4.
* **UNSAT, n ≥ 375.** The subformula consisting of entire clauses that
  mention only names 1 through 5 is unsatisfiable. It includes every
  empty clause.

These are sufficient conditions for an instruction bound. The program
tests for both cases on the actual file and needs no indication of which,
if either, holds. It includes [a fully charged fallback](../../reference/ram/README.md).
That search can still take exponential time in the number of used variables.

Both families admit arbitrarily many used variables and any valid syntax.
The first includes any formula in which every clause has a positive
literal, and likewise for negative literals. The second allows arbitrary
additional clauses. The direct tests cover both decisions for every
formula using only names 1 through 5. They also cover both decisions for
the [compact family](../challenge/README.md). When the positive clause
contains a name other than 1, set 1 false and all other variables true.
Otherwise the two clauses over 1 already contradict each other.

## Machine fixed for this result

Keep the byte length, resident input, freely supplied n, initially zero
other registers, empty work memory and separate instruction charges of
[MODEL.md](../../MODEL.md). The following model changes are explicit.

* Scalar width is W = max(64, ceil(log2(256(n+2)))). The fixed program has
  32 scalar registers in the scan and 57 in the fallback, sharing only n.
  In particular, the fallback starts with all its other registers untouched.
  The scan has four 64-bit mask registers and thirty 512-bit vectors.
  Neither count depends on n. Scalar AND-NOT computes (~a) AND b in one
  step, as in BMI1. Masks for low bits and interior positions are loaded by
  separate literal copies.
* In addition to byte reads, a register address allows a 64-byte unaligned
  vector read or a zeroing, byte-masked read. Only enabled bytes of the
  masked read are accessed. Lane 0 is the earliest byte. The scan computes
  each address and the last read mask explicitly. It neither reads past EOF
  nor requires padding, realignment or a transformed copy.
* Each operation below costs one. The vector operations are fixed-width
  AVX-512F/BW operations. A comparison writes a mask. Moving a mask
  between scalar and mask registers costs another step. A masked XOR
  leaves disabled lanes of its destination unchanged. There is no
  instruction for a whole clause, a variable-length token or a SAT test.

| [Listing](stream.ram) | Operation | Example x86 instruction |
|---|---|---|
| read64, readmask | full or masked zeroing load | VMOVDQU8 |
| splat8, splat64 | broadcast low byte or low 64 bits from a scalar | VPBROADCASTB/Q |
| eq8, ge8, eq64 | 64 unsigned byte comparisons or eight word equalities | VPCMPUB, VPCMPEQQ |
| putk, getk | move low 64 bits to or from a mask | KMOVQ |
| sub64, shr63 | eight subtractions modulo 2^64 or eight logical shifts by immediate 63 | VPSUBQ, VPSRLQ |
| vand, vor, vxor, mxor | bitwise logic, last with an eight-lane write mask | VPANDQ, VPORQ, VPXORQ |

The model counts abstract RAM instructions. It makes no claim about hardware
clock cycles, compiler register allocation, host I/O or instruction counts of
the compiled [C++ code](stream.cpp). The C++ program exercises the actual SIMD
operations. [Python](machine.py) executes each listing instruction. Both accept
**valid input** as required by the decision problem. Malformed file behavior
is unspecified. No prior validation or metadata besides n is used.

## Why subtraction works

Use positions 0 through 62 from low to high. Let T mark stops and H mark
hits, with no overlap, and let b be a one-bit incoming borrow. Compute
D = T − H − b. At a hit the outgoing borrow becomes 1. At a stop it
becomes 0. At ordinary positions it stays unchanged. In particular,

* at a stop the difference bit is 1 exactly when the incoming borrow is 0,
* at an ordinary position the difference bit equals its incoming borrow,
* the outgoing borrow for all 63 positions is bit 63 of a 64-bit difference.

This is the binary subtraction truth table. For a W-bit scalar, a negative
exact result is at least −2^63 and a nonnegative one is below 2^63.
The wrapped result exceeds 2^63−1 exactly on a borrow, even when W > 64.
The low 63 bits agree with the fixed-width calculation. A hit at any
position remains recorded until a stop. Thus T AND D marks precisely the
ends of segments containing no hit, with b transferring unfinished segments
across blocks.

## Reading and classifying the bytes

At byte offsets 0, 62, 124, ... strictly below n−1, load up to 64 bytes.
Use lanes 1 through 62 for new token positions. Lanes 0 and 63 provide
one byte of context on either side. Input byte 0 cannot be a body digit
on a valid file. Every later byte occurs once in an interior lane. A missing
tail byte is zero, which satisfies none of the positive byte tests.

1. Mark X where the byte is at least ASCII `c`, and E at LF, using only
   lanes 0 through 62. On a valid file, such high bytes occur only on
   the header or a comment. The first non-whitespace character of these
   lines is respectively `p` or `c`, so X starts suppression in time.
   Compute E − X − hidden. The borrow indicates suppression until LF.
   The first high byte is excluded explicitly by X, irrespective of its
   own difference bit. At lower non-LF bytes the difference bit is exactly
   the suppression state. Reprocessing the previous lane 62 as lane 0 is
   harmless because setting, clearing and leaving a bit alone are idempotent.
2. Let G mark bytes at least ASCII `0`. On the visible body it means digit.
   Keep positions with G, without G on their immediate left, and without
   either X or a suppression bit. This selects the first magnitude digit
   of each token. A minus sign is below `0`, and is detected by a separate
   shifted equality mask. The visible leading zeros are exactly terminators
   because names are canonical. Digits inside names, including zeros,
   cannot terminate a clause.
3. For each i from 1 to 5, test equality to its ASCII digit at a literal
   start with no G on its right. This is exactly the one-byte magnitude i.
   Hence, for example, `50` cannot be confused with `5`. The lookahead
   uses lane 63 even for lane 62. An identifier of any length needs no
   conversion to a numeric machine word.

Arbitrary horizontal whitespace, LF, comments between clauses or between
literals, long header fields and optional final LF obey the same argument.
The scan ignores precisely the data irrelevant to its decisions on valid
files. A fallback rereads and parses the original bytes in full.

## Two tests in the same pass

Let T mark clause terminators. A scalar hit at each name outside 1 through
5 gives a mask R of terminators without such a hit. These are exactly the
ends of the retained clauses. No literal is deleted from a retained clause.

Four groups of eight lanes enumerate all assignments to the five names.
In lane j the first three values are the low three bits of j, least
significant first. The group values for names 4 and 5 in order are
00, 10, 11 and 01. All names beyond 5 take the value of name 5. Initial
hits are the negative literals. XOR at the selected name positions flips
these hits exactly when their variable is true. Three constant mask
registers select the lanes. Each group transition changes just one set
of positions.

Each lane independently subtracts its satisfied positions from T with
its own incoming borrow. It ORs T AND D and R AND D into two histories
across all blocks. Zero history means no failed clause in the corresponding
formula. An empty formula therefore succeeds and an empty clause makes
every lane fail on both tests.

* Any passing full lane supplies an actual model on all used variables.
  The 32 lanes enumerate every valuation uniform outside 1 through 4
  up to the irrelevant values of unused variables.
* If all restricted lanes fail, a satisfying assignment is impossible.
  Any model would restrict to one of the 32 assignments on names
  1 through 5 and satisfy every retained clause.
* Otherwise transfer control to the unchanged [prefix.ram](../../reference/ram/prefix.ram).
  The branch is charged. The fallback has a separate register bank and
  sees the same n, original bytes and empty work store. Its narrower scalar
  interpreter gives the same trace since the reference range proof excludes
  overflow. Its own decision, output and halt are all included.

## Cost, termination and limits

All valid files have n ≥ 9. The block count is B = ceil((n−1)/62).
Each nonfinal block has at least 64 bytes remaining. The final block
has 2 through 63, so shifting 1 by the remaining length is legal and
the low-bit mask accesses exactly the remaining bytes. The final position
increment is at most n+60. Scalar address arithmetic fits W. The scan
terminates, and the finite reference search terminates if called.

The [interpreter](machine.py) enumerates all instruction paths cut at
`block` and `finish`. The cuts also allow a short load on a nonfinal
iteration, ruled out by the preceding length argument. The fixed part
has 163 slots, with the 258 fallback instructions following.

| Part | Charged steps |
|---|---:|
| Setup through the instruction before block | 30 |
| Each block including load, position change and branch | 100 |
| Extra steps for the sole masked tail | 4 |
| SAT exit, first passing group g in 0 through 3 | 5 + 3g |
| UNSAT exit | 26 |
| Transfer to prefix, first passing restricted group g | 15 + 3g |

Thus direct decisions use at most 100B+60, and direct SAT uses at most
100B+48. Since 62B ≤ n+60, for B ≥ 8 we have 100B+60 ≤ 2n+10.
For B ≤ 7 the former is at most 760, enough if n ≥ 375. Likewise
100B+48 fits for B ≥ 7, and for B ≤ 6 it is at most 648, enough if
n ≥ 319. These uniform cutoffs for this listing are sharp.

| Example from the [raw ledger](bench.csv) | n | Total | 2n+10 |
|---|---:|---:|---:|
| Empty formula | 9 | 139 | 28 |
| SAT first passing group 3 | 318 | 648 | 646 |
| SAT first passing group 3 | 319 | 648 | 648 |
| Compact UNSAT | 374 | 760 | 758 |
| Compact UNSAT | 375 | 760 | 760 |
| 10,000 names, mixed signs, SAT | 98,909 | 159,645 | 197,828 |
| 10,000 names, UNSAT retained clauses | 98,914 | 159,660 | 197,838 |
| 12 names, fallback SAT | 127 | 2,413,876 | 264 |

A fallback adds at most 100B+58 to the [reference total](../../reference/ram/README.md#instruction-bound).
It uses at most 13n+11 work words, or (13n+11)W bits. The scan itself
uses no work cells. Across both parts the register allowance is 88W
scalar bits, 256 mask bits and 15,360 vector bits, plus fixed control
and output state. Input occupies another 8n bits.

For k ≥ 6 let the first clause contain 1 through k and follow it by the
two opposite units on k. No clause lies entirely in the retained set.
The formula is UNSAT. For a SAT control, take the first clause 1 through
k−1 followed by −k in that clause, then clauses (i OR k) for each i < k,
then the unit −k. The unique used-variable model sets 1 through k−1 true
and k false. This violates uniformity outside 1 through 4, and again no
clause is retained. In either case the last name appears in every clause
and the final unit remains undecided until the last decision. No internal
node can conflict. The UNSAT search visits 2^(k+1)−1 nodes. False-first
order finds the SAT model on the penultimate leaf, visiting 2^(k+1)−2.
These examples limit this program on unrestricted input.

## Verification and reproduction

[Stream.lean](Stream.lean) checks the one-bit rule, arbitrary-length
guarded difference and uniqueness, endpoint extraction, carry composition,
literal and clause semantics, both direct decisions, uniform assignment
coverage and the n ≥ 375 inequality from 62B ≤ n+60. It uses decimal
identifiers minus one as natural indices. [All 18 public theorems](verify.txt)
have no axiom dependencies. The raw byte classification, mapping from the
listing to events and assignment lanes, path counts, and host implementation
correspondence have written arguments and finite checks. They remain outside
the kernel proof. No novelty claim is made for bitwise subtraction or SIMD.

Run from the repository root with Python 3.12.14, g++ 14.2.0, Lean 4.36.0
on PATH, and AVX-512F/BW for the native checks. The option `--no-native`
omits C++ on other hardware.

~~~sh
python3 -m research.stream.check | diff -u research/stream/check.txt -
python3 -m research.stream.check --sanitize | diff -u research/stream/sanitize.txt -
python3 -m research.stream.verify | diff -u research/stream/verify.txt -
python3 -m research.stream.bench | diff -u research/stream/bench.csv -
printf 'p cnf 7 2\n6 0 -7 0' | python3 -m research.stream
printf 'p cnf 7 2\n6 0 -7 0' | python3 -m research.stream.bench --by-pc
mkdir -p research/stream/build
c++ -std=c++17 -O3 -mavx512f -mavx512bw research/stream/stream.cpp -o research/stream/build/stream
printf 'p cnf 1 2\n1 0 -1 0' | research/stream/build/stream
~~~

The [test harness](check.py) checked 61,637 valid records including repeats.
[Normal](check.txt) and [ASan/UBSan](sanitize.txt) native runs matched all
decisions and 64 per-file lane results. Independent whole-line parsing and
a clause-by-clause 32-bit truth table checked each lane. Full truth tables
checked 61,629 small cases. The eight large cases used analytical witnesses
or direct contradictions. Hashes include framed bytes, answer, lane masks,
total steps and dispatch category.

* Ordered lists cover all 0–3 clauses of width 0–2 with repetitions and
  signs on each of four alphabets, {1,2}, {4,5}, {1,10} and {6,7}.
* Lane cases force each assignment by units, with separate fallback
  controls, and forbid all assignments or all but one by clauses.
* Syntax tests use the valid part of the reference lexical corpus and
  62 alignments of stressed files including ASCII controls in comments.
  Random tests use seed 1398035021. Compact tests use the two headers
  and every list of length 0–8 over names 1, 2 and 111.
* Controls include both decisions in reference families, the fallback
  construction above and each compact length from 300 through 449.
  Large cases use 10,000 names or compact lengths 100,000 and 100,001.

### Handoff · 2026-12-12

The general budget remains open. A concrete next experiment is choosing
the distinguished names from the input, while charging selection and
matching on arbitrary decimal strings. The control family above shows why
a fixed small set of names can miss even a pair of contradictory units.
