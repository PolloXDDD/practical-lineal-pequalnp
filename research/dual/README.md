# Two registers, six independent names, all identifier lengths

[Scalar model and binary encoding](../word/MODEL.md) · [fixed listing](listing.txt) ·
[Python](solver.py) · [C++](solver.cpp) · [tests](tests.txt) · [benchmark](bench.csv)

The solver is exact on every valid input. It selects the following direct
cases during the scan, without being told which case applies. Write n for
all bytes of the incoming code, including the long-name payloads.

* A model exists assigning the same value to every name from 6 onward.
  The answer is SAT within **2n+8**.
* The subformula of clauses using only names 1 through 6 is inconsistent.
  The answer is UNSAT within **2n+9**.

Together they cover all formulas on the first six names. They allow
arbitrary additional variables in either case under the stated conditions.
They strictly extend the two tests in [the previous program](../word/README.md).
Every assignment uniform from 5 onward is uniform from 6 onward. Every
contradiction on the first five names persists on retaining the sixth.
The previous cases (6) ∧ (¬6) and (5) ∧ (¬6) move from 884 and 1138
steps to 41 and 40 on inputs of 16 bytes each.

## Why the extra column fits

A truth table in each of two registers uses all 64 assignments on 1–6.
For each sign of each name, OR its truth mask into the current clause.
Every larger name uses the mask of 6 with the actual sign. The instruction
address remembers whether the clause is still entirely on 1–6. At a
delimiter the lower register intersects with the clause, and the upper
one does so only for a retained clause. After the last delimiter each low
bit is exactly the truth value of the whole formula on its corresponding
uniform assignment. Each upper bit is exactly the truth value of the
retained subformula. A full model must restrict to a passing upper bit.
The empty file immediately succeeds. Empty clauses clear both registers.

Both host programs compute these assignments and the two loop states
explicitly. The C++ masks are generated from the binary digits of every
row. Python spells them out. On valid input the first payload word of any
escape gives the polarity and the remaining words end at the first clear
continuation flag. This is enough for both tests. An uncertain result
resets the input pointer and enters the [shared exact continuation](../word/search.hpp).
Its Python counterpart and the relocated scalar code implement the same
normalization, then the same false-first search. See the [proof and cost
derivation](../word/README.md#general-continuation). This continuation
still has exponential worst cases. For example, both delayed families
there still require the same search for d ≥ 2. The contradictory units
(7) ∧ (¬7) also need the continuation.

## Ledger

The program has 384 reachable instructions in a span of 1,806 slots and
26 registers. Unused addresses contain halt, with no jump or fallthrough
to them. The arrangement is fixed for every input. The two kinds of
read loop differ in a shift by 3 or 7. For a code x between 2 and 13 the
computed jump goes to address 8x or 128x, respectively. After its OR,
the next read begins without a separate jump. In either state code 1
jumps to an escape transfer. Code 0 goes straight to the delimiter.
Codes at least 14 branch before any computed jump.

| Segment | Charged steps |
|---|---:|
| Entry at 0–4 | 5 |
| Empty file, 5–6 | 2 |
| Compact core literal, seven dispatch instructions and OR | 8 |
| Compact outside literal, five dispatch instructions, 112–113 and OR | 8 |
| Escape, seven dispatch instructions and slot 8 or 128 | 8 |
| m ≥ 2 payload words, 139–141, 142–145 repeated m−1 times, then 146, optional 147 and OR | 4m+1 or 4m+2 |
| Core delimiter, three instructions and 148–152 | 8 |
| Mixed delimiter, three instructions and 122–125, plus 126 if final | 7 or 8 |
| Final test through SAT, UNSAT or jump to continuation | 3, 4 or 3 |

Each word costs at most eight including control. Thus for t=n/4
the charged prefix costs at most 8t+9, including output and halt on a
direct decision. Its work storage is empty. Counts and shifts fit the
same scalar word as before. After the jump to 1672, add the earlier
continuation costs with N visited search nodes. The complete time is
at most 54 + 132n + (17t+16)N, the address span at most 26n+15 work
words. Space in bits includes the word width. Host validation, file I/O
and simulator diagnostics are separate from the valid-input RAM count.

## Formal and experimental evidence

[Dual.lean](../../formal/Dual.lean) proves clause and stream invariants by
induction in read order, coverage and the inclusion of the five-name tests.
[DualCost.lean](../../formal/DualCost.lean) defines the list of instruction
addresses for each path, including the repeated long-payload loop.
`decisionBudget` establishes either correct answer in at most 2n+9 entries
on the covered family. `budget` bounds the initial path through the
transfer on other inputs. The theorem uses decoded CNF with the canonical
byte-length formula. Correspondence of paths to the interpreter, explicit
integer masks, byte decoding and host implementations needs a separate
machine refinement proof.

The complete differential run used 122,126 valid records. It includes all
ordered streams of at most five words over names 1–7, every subset of the
16 full-width clauses on four names, forced columns, long keys, random
sparse cases and delayed cases. Direct answers covered 113,820 SAT and
7,468 UNSAT records. Of these 1,203 had previously continued to search.
These counts describe this corpus alone. The comparison checks an
independent truth table, the exact first-pass instruction count and all
reachable locations. The quick sanitizer run used 4,309 valid inputs.
Reproduce from the repository root.

~~~sh
python3 formal/check.py
python3 -m research.dual.program | diff -u research/dual/listing.txt -
python3 -m research.dual.check --quick --sanitize | diff -u research/dual/sanitize.txt -
python3 -m research.dual.check | diff -u research/dual/tests.txt -
python3 -m research.dual.bench | diff -u research/dual/bench.csv -
python3 -m research.dual.solver < instance.bin
g++ -std=c++17 -O3 research/dual/solver.cpp -o /tmp/dual
/tmp/dual < instance.bin
~~~
