# Separators can carry a decision

## Scalar result

[Compact.lean](../../formal/Compact.lean) proves a lower bound at every
byte length n ≥ 21 in the [scalar model](../../MODEL.md). A base file
has exactly one used variable and no leading zeroes, comments or padding.
Its first clause repeats the literal 1. For example, here are three
equal-length valid files, each with a final LF.

```text
p cnf 111 2
1 1 1 0
-1 0
```

```text
p cnf 111 2
1 2 1 0
-1 0
```

```text
p cnf 111 2
1 111 0
-1 0
```

The first formula forces contradictory values of variable 1. Either
of the others can be satisfied by setting variable 1 false and the new
variable true. In the third file the second separator was replaced by a
digit. This works for **every** space between two positive occurrences.

Let e be 0 for header bound 111 and 1 for bound 1111. With k + 1 copies
of the positive literal the file has n = 21 + 2k + e bytes. We exhibit
s = 2k + 1 distinct essential addresses, so s ≥ n − 21. A solver with a
common budget T for these inputs must read every one on the unchanged
file. The actual start registers contain only 0 and n. The ten different
ASCII bytes on this file have decimal values 10, 32, 45, 48, 49, 50, 99,
102, 110 and 112. Thus at least s − 12 separate instructions must create
addresses, even if the program has arbitrarily many registers.

Write Q for the number of noncontrol instructions in the relaxed trace.
The [control argument](../ram/README.md) gives Q(P + 1) ≤ (T + 1)P
for a concrete program of P slots. Since 2n ≤ 2s + 42 ≤ Q + 54,
the following is necessary for correctness on this promise.

```text
2n(P + 1) ≤ (T + 1)P + 54(P + 1)
```

In particular T = 2n + b fails at every n ≥ 21 with
2n > (b + 1)P + 54(P + 1). At P = 128 and b = 10 the first such integer
length is 4,188. The lower bound applies even if only the files at that
single length are required. It neither excludes higher linear constants
nor provides a superlinear SAT lower bound. The Lean proofs check the
bound against the direct instruction interpreter, including the exact
file serialization and Boolean semantics on this family.

## Change just the input load convention and minimum register width

Use the [earlier packed model](../packed/README.md). Input resides in
aligned little-endian cells of eight bytes each. Register width is at
least 64 bits. The input length and the budget still count **bytes**.
A cell index must be in a register. No address update or branch is free.

The promise for this experiment includes every file in `Compact.CorrectAt`.
Use exactly one of the two headers above with bound 111 or 1111, the
trailing bytes `0\n-1 0\n`, and zero or more positive names in the middle.
Each name is a canonical positive decimal identifier bounded by the header
and followed by exactly one space. Here *all* such identifiers are allowed,
including two-digit names and names containing zero. The program need not
check the promise. A general solver would need to handle all other inputs.

A promised file is UNSAT if and only if every positive name is 1. This
includes the empty positive clause. Every UNSAT positive body is some
number of copies of the two-byte string `1 `. Its header is 12 bytes on
odd lengths and 13 bytes on even lengths, since the fixed suffix has 7
bytes. Therefore **there is just one UNSAT string per possible length**.
Compare the actual bytes to that candidate. An instance containing other
identifiers may have the opposite header parity. The comparison includes
the differing header bytes, so it detects that possibility too.

The first eight bytes and the last seven are fixed by the promise. Number
input cells from zero. For m = floor((n − 8)/8), cells m down to 1 include
exactly the bytes still needed, plus at most seven unused high lanes of m.
Even cell m is complete because 8m + 7 ≤ n − 1. The following expected
cells use the literal escape `\n` for one LF. A final space before the
closing quote counts as a byte.

| n | Cell 1 | Cells 2 through m |
|---|---|---|
| odd | `"1 2\n1 1 "` | `"1 1 1 1 "` |
| even | `"11 2\n1 1"` | `" 1 1 1 1"` |

XOR with the appropriate expected cell and mask out unused high lanes of
cell m. If m = 1 both the first-cell rule and the mask apply. A nonzero
difference gives SAT. Finishing with every difference zero gives UNSAT.

[packed.py](packed.py) lists all 39 instructions and interprets them one
by one. Steps 0–17 take 16 instructions on even n and 15 on odd n.
Steps 18–20 start cell m. Each cell above index 1 costs six instructions
when the next cell is needed. The final cell uses three instructions to
load, decrement and branch, two to handle the comparison and three to
test, output and halt. An early SAT exit costs no more. Thus

```text
T ≤ 18 + 6m − (n mod 2) ≤ 12 + 3n/4 ≤ 2n + 10    for n ≥ 19.
```

All shifts are at most 56, the counter decreases to zero, and no address
or arithmetic result wraps. There are no work cells. The program and
register file have constant size in words. This instruction bound is a
written proof on the stated promise. It has no formal Lean verification.
The test adapter in [packed.cpp](packed.cpp) assembles cells explicitly
for portability. Its framing, host compilation and machine time are
separate from this abstract instruction count.

## Reproduce

Use the root directory, assertions enabled, CPython 3.12.14 and g++ 14.2.0.
The scripts use no solver dependencies or randomness.

```sh
python3 formal/check.py
python3 -m research.challenge.check | diff -u research/challenge/check.txt -
```

[check.py](check.py) compares both implementations, two parsers and
complete truth tables. [Recorded results](check.txt) include repeated
cases between domains. The column `base_sensitive` counts the designated
positions proved essential. The column `scalar_min_P128` is the least
nonnegative T satisfying the displayed necessary inequality at P = 128.
It is a lower bound, with no claim of attainability.

* `compact` takes both headers and all lists of 0 through 8 positive
  literals from 1, 2 and 111.
* `changes` checks every designated position separately for each length
  from 21 through 149, including both parities and the original files.
* `extended` inserts each allowed identifier up to the declared bound
  after zero through four copies of 1, followed by zero or five copies.
* `large` takes the unchanged file and three single-digit variants on
  each of five lengths near the threshold and around 100,000 bytes.

Two deliberate failures mark the promise boundaries. The
[earlier packed program](../packed/program.py) misses the new literal 111
on a compact file where the space between two 1s changed. The program
here misses a change from −1 to −2 in the negative unit when the positive
clause is simply 1. Both examples are valid SAT files outside the promise
of the respective program.
