# Moving six-variable projection with a charged input pass

[Machine and binary encoding](../word/MODEL.md) · [listing](listing.txt) ·
[Python](solver.py) · [C++17](solver.cpp) · [Lean 4](Connect.lean) ·
[benchmark](bench.csv)

**Result.** A fixed deterministic program decides arbitrary finite CNF.
It reaches **2n+10** for every formula on names 1 through 6 and for a class
of connected formulas using arbitrarily many distinct names. It tests
eligibility while reading the input. The complete continuation for inputs
outside the window can take exponential time. No general linear bound is
claimed.

In the window, there are just 12 initialized work words. For a stream of
at least 336 bytes with nonempty clauses, a sufficient condition for the
instruction bound is

    L ≥ 47 + 56S + 5X.

Here L counts literal occurrences, S counts advances of the window, and
X counts changes between compact and extended literals, even across
clause boundaries. The stream must also obey the window rule below.
All n bytes, control flow, parsing, initialization, arithmetic, output
and halt are counted. No externally supplied ordering or decomposition
is used. The input order itself matters.

## Why this works

A common feature of tractable cases is a small description of the
information the unread constraints can still use. In Horn propagation,
a newly forced truth affects its incident clauses. Binary implication
graphs preserve consequences by directed reachability. A read-twice
variable with opposite signs can be eliminated by resolving its two
clauses. A tree decomposition can preserve feasible assignments on a
separator. These methods require different structural hypotheses.
The following program makes one such separator explicit and charges
every operation maintaining it. Existential elimination is a standard
idea. No priority claim is made for it.

Use one-based positive names. The current six positions are
b, b+1, …, b+5. Initially b is 1 when the first literal uses names
1 through 6, the first name itself for any other compact literal, or
2³¹ when the first literal is extended. A current name may be used as
often as desired. Name b+6 causes b to increase by one. Any other
name outside the window leads to the general solver on the original
input. A forgotten name therefore never reappears along a completed
window path. No lookahead or separate computation of last occurrences
is required. An empty clause can already certify UNSAT.

Each bit position of a 64-bit word corresponds to a valuation of the
six names, oldest bit first. Let F be the conjunction of finished clauses
and P the disjunction of the literals already read in the active clause.
The program maintains two words M and C. For every row r,

* M(r) records whether **some** assignment extending r satisfies F.
* (M AND C)(r) records whether **some** assignment extending r satisfies
  F AND P.

Initially M is full and C is zero. For a literal in the window, its truth
is fixed on r, so OR into C preserves the second invariant. At a delimiter
replace M by M AND C and reset the unfinished disjunction. The first
literal of the next clause can overwrite C directly.

For a shift, write Q for existential elimination of the oldest bit and
duplication over both values of the incoming bit. Replace the pair by

    M' = Q(M)
    C' = Q(M AND C).

If there is no unfinished literal, update only M and let the next load
initialize C. Previous literals use no name as large as the incoming
one. Thus any witness for an old row can be changed on the incoming bit
without invalidating F or P. Conversely, any witness for a new row
determines the old value of the forgotten bit. This proves both directions
of the projection. Since Q(M AND C) implies Q(M), the second invariant
holds after forming M' AND C'.

The conjunction before projection is essential. For example, take
(−1), (1 OR 7), (−7). Just before 7, only rows with 1 false can satisfy
the first clause, but only rows with 1 true can have hit the unfinished
clause. Calculating Q(M) and Q(C) independently would let incompatible
witnesses mix and produce a false SAT result. The specified transfer
works even with many advances inside the same clause. It can handle a
clause of arbitrary width without building the clique on its variables.

At the final delimiter, M is nonzero exactly when F has a model. This
proves soundness and completeness of the completed scan. The first pass
for short inputs is the same invariant in a fixed window with no shifts.
A rejected scan makes no decision. Slots 602–735 are the relocated
[general continuation](../word/README.md#general-continuation), taking
its input from the original byte stream. It initializes its own tape,
trie, assignment and truth table, so no prior mask values influence
the result. Each pass consumes finite input or transfers control. The
continuation terminates by finite depth-first traversal.

## Two-point modular transfer

The sum coordinate of the two-point Walsh–Hadamard transform of the
child bits u and v is u+v. Its residue modulo 128, or even modulo 3,
is nonzero exactly when u OR v is true. Take this nonzero test **at
every individual elimination** and feed the resulting bit to the next
step. Then no modular wraparound of the witness count matters. This
applies independently to M and M AND C, preserving the shared witness
in the open clause. `mod128Shift` proves this semantics for any shift
after an accepted trace. An unrestricted sum before testing would lose,
for example, all 128 witnesses of a free seven-variable block modulo
128. The listing uses the equivalent OR. There is no charged matrix
construction or unbounded transform. This observation controls the
magnitude of the entries. The number of boundary rows still grows
exponentially with the window width.

## Binary implementation and precision

Each compact literal is one 32-bit code 2v+s, with s = 1 for a negative
literal. Zero ends a clause. Word 1 introduces the base-2³¹ digits of a
larger code, least significant first and with continuation bits. The caller
supplies valid bytes and n. The separate malformed-input tests use adapters.
There is no free conversion from ASCII. The program uses the ordinary
[scalar word model](../word/MODEL.md) including modular subtraction.

* The register called base contains 2b. A compact code minus base gives a
  signed-literal table index d. An unsigned difference below 12 is local.
  Values 12 and 13 are precisely the two polarities needing a shift.
  Negative mathematical differences wrap to values above 13.
* For an extended code the low payload gives the difference modulo 2³¹.
  A local candidate or a one-step advance must have exactly that residue.
  Reject residues greater than 13. After any advance, base+d still denotes
  the same candidate. Its low 31 bits already agree. Shift the candidate
  right by 31 and compare each subsequent digit by subtracting and masking
  the low 31 bits. Shift again and repeat until the last flag. Require
  the remaining high part to be zero. These checks accept exactly the
  proposed code even if other identifiers are many thousands of bits.
  A tentative advance that fails this check leaves only discarded state.
* The initial base is at most 2³² and increases by at most two per literal.
  Even the largest candidate is at most 2³²+2(n/4)+13. This fits
  w = max(64, ceil(log₂(256(n+2)))). For n ≤ 2³² the 64-bit minimum
  suffices. Above that, 256(n+2) exceeds the expression. Subtraction
  modulo 2^w preserves the low 31 bits. No variable-length integer is
  an operand in the program.
* For projection the two 32-bit halves represent opposite oldest bits.
  OR them and keep the low 32 bits. For shifts 16, 8, 4, 2 and 1 in
  descending order, OR with a left-shifted copy then AND with the
  repeating mask of that many low ones and high zeros. At each stage
  a packed group of 2s bits splits into two groups of s bits at
  distance 2s. Thus original bit j ends at 2j. The final shift by
  one and OR duplicate each bit to both incoming assignments. All
  intermediates fit 64 bits. This operation costs 3 + 5·3 + 2 = 20
  ordinary instructions. The constants in the listing are fixed
  immediates. No bit-deposit instruction is assumed.

The Python kernel independently duplicates bits by a loop. The C++
kernel uses the shift network. Their input readers produce the same
little-endian codes. Python tests a high digit with XOR and the
machine and C++ compare by modular difference. Both test equality modulo
2³¹. The host kernels can validate high digits before committing a
shift. The listing may tentatively project first. A mismatch discards
the whole state in every implementation. Each accepted literal, shift
and delimiter therefore preserves the same two tables in all three
executions, up to overwritten C at a clause boundary. Each failure
restarts with the same exact search. This is a written equivalence
argument within the host resource limits. The ledger counts the listing
and excludes the host diagnostic and validation wrappers.

## Instruction ledger

The [generator](program.py) builds 736 slots and uses 29 registers
independent of n. Let t = n/4 be the number of encoded words.

**Short first pass.** Slots 0–1 test the 336-byte cutoff. If n < 336,
slots 2–5 initialize and select the empty-input case. Empty input costs
8 including output and halt. Each literal on 1 through 6 follows seven
instructions and one OR at address eight times its code. Every normal
delimiter costs 8, including its input read, and the final success costs
two more. A contradiction at word j costs 6 + 8(j−1) + 7. Thus the short
pass alone answers on names 1 through 6 in at most 2n+8. If another
compact name is encountered it costs five for that word before the
window restart. An escape costs eight. Earlier words cost eight each.
Let P include slots 2–5 and all of this speculative work before a restart,
or zero for n ≥ 336.

**Window startup.** An initial empty clause takes five more instructions
at 119–121 and 600–601. Otherwise initialization beginning at 119 costs
A = 45 for a first name 1 through 6, 46 for a different compact name,
or 43 for an extended name. It includes inspecting the first code,
35 instructions to create the twelve work entries and selection of the
starting mode. The first literal is reread and charged. Set D = 2+P+A.

| Action in a completed scan | Charged instructions |
|---|---:|
| Compact first literal, other literal | 6, 7 |
| Extended literal of q words including escape, first or other | 8q−2, 8q−1 |
| Change of mode between adjacent literals | 4 extra |
| Compact shift on first or other literal, 228–255 or 256–304 | 28, 49 extra |
| Extended shift on first or other literal, 521–545 or 548–593 | 25, 46 extra |
| Jump after eight body literals, 227 or 518 | 1 extra |
| Delimiter in compact or extended mode | 9, 8 |
| Final test, output and halt on either answer | 3 |

An ordinary compact head has two input operations, a subtraction, a
comparison, a branch and one load. Body positions add one OR.
An extended head uses four instructions on the escape, six on the first
payload, two to form the expected high part, eight on each of the q−2
remaining payload digits, one check of the residual and one load.
Changing from compact to extended takes eight instructions to reach the
payload instead of four. Changing from extended to compact reaches the
subtraction after six instead of two. Advances use a range test and
branch, two updates, a 20-instruction projection and a resumption jump.
Compact advances include three extra checks. An unfinished clause adds
one AND and another projection. After a mode change or advance, the
body resumes at position zero of the unrolling. Each repeat jump can
therefore be charged to eight distinct body literals.

Let E be the number of clauses ending in extended mode. Let F and G
count compact shifts at a first and later literal, respectively. Let H
and I be the extended counterparts. Set S = F+G+H+I and let J be the
actual number of repeat jumps. For a completed scan without empty clauses,

    T = 2n + D + 3 − L − E + 4X + 28F + 49G + 25H + 46I + J.

One extra saved instruction per head pays for the ninth instruction
of a compact delimiter. A later empty clause costs 8 in compact mode
or 7 in extended mode including output and halt, in place of processing
that clause and the final exit. Earlier clauses retain their charges.

**Sufficient bound.** For n ≥ 336, D ≤ 48 and 8J ≤ L. If L ≥ 47+56S+5X
then 8(41+49S+4X) ≤ 7L. Consequently 41+49S+4X+J ≤ L, which gives
T ≤ 2n+10. The stronger exact formula also applies to many streams
outside this condition.

**All formulas on names 1–6.** For n ≥ 336 and no empty clause there
are C clauses with L+C ≥ 84. Here D = 47, S = X = E = 0 and
8J ≤ L−C. Thus 2(L−J) ≥ L+C ≥ 84, yielding T ≤ 2n+8. If an empty
clause follows a prefix of p words, its total cost is at most
47 + 8p − p/2 + 8. The remaining t−p−1 words go unread. Since
p/2 + 8(t−p−1) ≥ (t−1)/2 ≥ 83/2, this exit also fits the budget.
The initial empty case and smaller sizes were covered above.

**Complete solver.** A failed scan spends at most 61 instructions per
window word even when charged for a change, a mid-clause advance
and a repeat on every compact literal. An extended literal costs at
most 8q+51 before rejection or acceptance, bounded by 61q. A first pass
costs at most 4+8t beyond dispatch. Including all initialization, at
most 55+69t precedes the continuation. Let N count the continuation's
search visits, zero on direct runs. By the [shared ledger](../word/README.md)
the rest takes at most 47+509t+(15t+16)N. A conservative bound is

    T ≤ 128 + 150n + (17t+16)N,
    N ≤ 2^(max(0,k−5)+1) − 1,

where k is the number of distinct names. Work cells are confined to
the first 26n+15 words including the window's addresses 0 through 11.
The direct path uses zero or twelve words. The full bound gives O(n)
working words and O(n log(n+2)) working bits. Input occupies 8n bits.

## Connected family and real costs

For k = 6+h consecutive names starting at 1, let yᵢ denote variable i
when i is odd and its negation otherwise. Assert y₁ through y₅ by units.
For z = 6,…,k require y_z to equal the majority of the preceding five
y values. For every triple a,b,c among those five include both clauses

    ( y_z OR −y_a OR −y_b OR −y_c )
    (−y_z OR  y_a OR  y_b OR  y_c ).

Each triple of true inputs forces a true output. A false majority analogously
forces a false output. Append a unit requiring either y_k or its opposite.
The unique forced values are all y true. Thus the two variants are SAT
and UNSAT. These are connected width-four formulas with twenty distinct
gate clauses per output. The first literal of each gate is the new output.
Every advance therefore happens at a clause boundary.

Here L = 86+80h, S = h, and J = 0. Before the escape threshold, the
exact cost for either outcome is 2n−36−52h. With unbounded k, at most
five gates can contain both compact and extended names. The preceding
gates are compact. If only one to four mixed gates occur there are at
most 4·80+1 changes, counting a possible final unit. If all five occur,
the fifth ends with an all-extended triple in the generator's order.
No later change occurs. Charging one per literal of these gates then
gives at most 400. For h < 82 there are no changes. Otherwise
47+56h+5·400 ≤ 86+80h. The sufficient
bound holds for every k, including the transition to multiword codes.
Starting at 2³¹ instead gives entirely extended literals, the first five
units at that offset, and T = 2n−64−75h. No relabeling pass is assumed.

| Case from [bench.csv](bench.csv) | Bytes | Steps | 2n+10 |
|---|---:|---:|---:|
| 42 units, either outcome | 336 | 680 | 682 |
| Majority, start 1, 10,000 names, either outcome | 3,998,048 | 7,476,372 | 7,996,106 |
| Majority, start 2³¹, 1,000 names, either outcome | 1,034,896 | 1,995,178 | 2,069,802 |
| Majority, start 2³¹−6, 7 names, either outcome | 1,016 | 2,105 | 2,042 |
| One positive clause of 10,000 names | 40,004 | 559,764 | 80,018 |
| Return to a forgotten name, parameter 12, UNSAT | 236 | 4,078,256 | 482 |

The third majority start shows why accounting for encoding changes matters.
The single long clause shows that a direct decision can exceed the target.
For the [delayed family](../word/check.py) with d ≥ 6, the leading clause
advances past name 5 before a later clause mentions it again. The scan
transfers to the full search, with N = 2^(d+1)−1 on UNSAT and one fewer
visit on SAT. There is no dependence on a supplied promise in any example.

## Verification and resumption

Run from the repository root with Python 3.12, a C++17 compiler such as
g++ 14 and Lean 4.36.0 on PATH.

~~~sh
python3 -m research.connect.program | diff -u research/connect/listing.txt -
python3 -m research.connect.check --quick --sanitize | diff -u research/connect/sanitize.txt -
python3 -m research.connect.check | diff -u research/connect/tests.txt -
python3 -m research.connect.bench | diff -u research/connect/bench.csv -
python3 -m research.connect.verify | diff -u research/connect/verify.txt -
python3 -m research.connect.solver < instance.bin
g++ -std=c++17 -O3 research/connect/solver.cpp -o /tmp/connect
/tmp/connect < instance.bin
~~~

The [test harness](check.py) checks Python, C++, the listing interpreter,
an independent set of live rows with a path ledger, and exhaustive
assignment evaluation. [The full run](tests.txt) contains 73,755 valid
records including repeats. It covers every ordered stream of at most five
words on names 1 through 7, all five-token streams on five names around
2³¹, all 64 old rows and both signs in a projection test, every position
of each unrolling, seeds, long-name aliases, both outcomes and all
736 instructions. It checks another twelve malformed records at the adapter
boundary. [The short sanitizer run](sanitize.txt) covers 6,962 valid
records. Every [scalability record](bench.csv) was executed by all three
implementations. The large records use the family proofs as oracles.

[Connect.lean](Connect.lean) proves initialization, the two mask invariants,
literal and delimiter updates, forgetting at any position, both answers on
arbitrary accepted abstract traces, and the stated budget implications
from their ledger hypotheses. The [independent dependency audit](verify.txt)
checks all 42 public theorems. `projectBits` follows the symbolic source
positions of every output bit through the complete shift and mask network.
Its argument ranges over arbitrary input words. `packedShift` connects
both updates to the Boolean masks, and `packedAnswer` proves that a
nonzero 64-bit model table at the end is equivalent to satisfiability.
Byte parsing, trace extraction from the listing, the correspondence
of the host languages and the enumeration of instruction paths still
use written proofs and finite checks.

The logical next target is to retain sufficient information for a
forgotten variable that returns. Any such extension must preserve the
common witness of F and P and pay for its lookup without prior knowledge
of the unread suffix.
