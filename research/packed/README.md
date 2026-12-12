# Testing the dependence on one-byte reads

**A restricted positive result.** The [single-byte obstruction](../ram/README.md)
relies on the choice of input operations. Here is an explicit change of
model and a 30-instruction program which meets the cap on precisely specified
promised inputs, including all the examples used by the Lean digit argument.
It fails on other valid DIMACS files. It has no role as a general solver.

## Input and model

For d ≥ 1 take the exact ASCII header `p cnf V 2` followed by LF, where
V is d nines. Next come k ≥ 0 positive names of d digits each, consisting
only of 1 and 2, each followed by a space. Finish with `0`, LF, a minus
sign, d ones, a space, `0` and LF. There are no other bytes. Thus

$$n=k(d+1)+2d+15\ge17.$$

The caller promises this grammar. Verification of the promise is outside
this restricted decision problem. Arbitrary instances would require a
separate test and fallback. Restricting k to d and taking all ones or a
single substitution of a 2 already admits the scalar lower bound.

Keep the ordinary scalar instructions of [MODEL.md](../../MODEL.md)
except for the following explicitly changed conventions.

* The byte count n is still the actual file length. Input is initially
  resident in consecutive aligned **eight-byte** memory cells. Load by
  register cell index returns one little-endian 64-bit cell. This replaces
  the one-byte input instruction. Bytes beyond EOF in the last physical
  cell are arbitrary and contribute nothing to n. No transposition or
  copying into a second representation takes place on the machine.
* The register width is the larger of 64 and the repository word width.
  A load zero-extends, right shift is logical, and left shift discards
  bits beyond the register width. Constants are fixed and fit in 64 bits.
  Every arithmetic, load, move, bitwise, branch, output and halt operation
  listed in [program.py](program.py) costs one. The inputs are n and the
  resident file. This model makes no claim about disk or network transfer.

## Why it works

The negative unit forces the all-ones identifier false. A positive name
can still be made true exactly when at least one positive digit is 2.
Ignore input cell zero. Its eight bytes are `p cnf ` and the next two
characters, which cannot include a 2. The first 2 in the file is the
clause count at index d+7 ≥ 8. All bytes after the first cell are from

```text
space  LF  -  0  1  2  9
```

Only ASCII 2 in this set has both bits 1 and 5 set, numbering from zero.
For a word x the three separate operations

```text
y = x >> 4
y = x & y
y = y & 0x0202020202020202
```

therefore mark one bit at position 8j+1 for each occurrence of 2 in lane j.
At those positions the bit shifted into place is always from the same
byte. The last word is first shifted left by eight times its number of
unused lanes. This keeps every valid byte and moves unused bytes beyond
the mask. This remains true with registers wider than 64 bits.

Visit words from last to first, excluding cell zero. If a marked lane
matches a mark already seen, two occurrences exist and SAT follows.
Otherwise OR in the new marks. While no collision has occurred, each
set bit in the accumulator corresponds to exactly one occurrence. At
the end there is at least one because of the header. Subtracting one
clears the least significant set bit and changes no higher bit. AND with
the old value is positive exactly when at least two bits were set. Thus
the program decides both outcomes on its promise, even when k = 0.

## Exact cost

The 30 entries of `CODE` include all constants, branches, the output
and halt. Lines 0 through 10 initialize registers. There are
$m=\lfloor(n-1)/8\rfloor$ words to visit. Each takes at most nine
steps, lines 14 through 22. The first uses lines 11–13 in place of 14,
adding two steps. The final decision uses five steps on either exit
from lines 23–25. A branch directly to 28 is cheaper. Hence

$$
T(n)\le 11+2+9m+5\le 18+9n/8\le 2n+10.
$$

The loop counter starts at m ≥ 2 and decreases until zero. All shifts
are at most 56. No address wraps. No work cells are used. The finite
register file and fixed program use constant words. The word count in
the input memory is linear in n.

## Falsification and reproduction

The valid file below is **outside** the promise. It is SAT, but the
program returns UNSAT. The positive numeral 4 evades the bit test.

```text
p cnf 9 2
4 0
-1 0
```

From the root, use CPython 3.12.14 and a C++17 compiler (tested with
g++ 14.2.0). Run without Python optimization.

```sh
python3 -m research.packed.check | diff -u research/packed/check.txt -
```

[check.py](check.py) enumerates every digit pattern with 1 ≤ d ≤ 8
and k d ≤ 16, then every single change at k = d for 1 ≤ d ≤ 32. It
compares [the interpreter](program.py), [a C++ implementation](packed.cpp)
and independent truth tables after the reference parser. Both zero and
all-one slack bytes are tested. Larger rows report exact counts from the
interpreter. [Recorded output](check.txt) includes repetitions between
the two domains. The C++ adapter builds the test cells explicitly.
Its framing and the Python simulation overhead are outside the abstract
instruction trace. The bound is on that trace only.
