# Two decisions in one 64-bit word

[Input and instruction set](MODEL.md) · [listing](listing.txt) ·
[Lean semantics](../../formal/WordBounds.lean) · [results](tests.txt) ·
[scalability](bench.csv)

This is a deterministic, exact program for arbitrary CNF. **There is an
explicit 2n+8 bound for a subset of its executions.** The remaining
executions use a complete search. The program tests the subset during
ordinary input processing, with no promise supplied to select the path.

## The positive guarantee

Write n for the full binary input length in bytes. First consider streams
in which every name v has 1 ≤ v < 2³¹. Every literal and clause delimiter
then takes four bytes. Use conventional one-based names.

* If the formula has a model assigning every name from 5 onward the
  same value, the program returns SAT within 2n+8 operations.
* If the clauses using only names 1 through 5 are jointly unsatisfiable,
  the program returns UNSAT within 2n+3 operations.

The union includes every formula on the first five names, all-positive
formulas without empty clauses, and arbitrary extra constraints in the
second case. It permits arbitrary clause order and width, a mixture of
signs and any number of repetitions. Compact names come from a finite
universe. The first two guarantees make no small-variable assumption
within that universe. If a long name occurs, an UNSAT decision reached
before the first escape still meets the bound. The continuation admits
unboundedly many distinct variables and unbounded identifier length.

### Proof for the first pass

Bit j of the lower 32 bits represents the assignment whose value at
variable v is bit min(v,5)−1 of j. Bit 32+j of the upper half uses the
same assignment on 1 through 5 and accepts every other literal regardless
of sign. Thus OR within a clause and AND between clauses leave exactly
the models of the identified formula below and those of the subformula
on 1 through 5 above. For each j a set lower bit implies a set upper bit.
After a delimiter, zero in both halves means that even the subformula
has no model, a permanent contradiction. At end of input a nonzero low
half supplies an actual satisfying assignment. The empty conjunction
succeeds. An empty clause has zero mask. The program passes the undecided
case and any encountered escape to the full search.

These two characterizations and their implications for the original CNF
are proved for arbitrary formulas in Lean. The 32 column positions have
all possible Boolean patterns. Their masks in the listing are the
alternating runs of length 1, 2, 4, 8 and 16, each repeated in both
halves. The outside-name masks replace the high half by all ones.

### First-pass ledger

All slot references are to [the generated program](listing.txt).
The seven-instruction reading sequence at 9 is replicated immediately
after every literal OR. There is no jump back to pay after that OR.

| Path | Instructions executed |
|---|---:|
| Initialize registers and test the length, 0–3 | 4 |
| Name 1–5, read, advance, test zero, compare, branch, shift, jump, OR at 8x | 8 |
| Other compact name, first five instructions, 96–97 and one OR | 8 |
| Escape, first seven instructions and jump at 8 | 8 |
| Delimiter, first three instructions and 114–118 | 8 |
| Contradictory delimiter, first three, 114–115, output and halt | 7 |
| Final low test 119–120 and successful output and halt | 4 |

Empty input costs 6. For t = n/4, a nonempty direct SAT execution costs
4 + 8t + 4. An UNSAT execution stopping at word j costs 4 + 8(j−1) + 7.
The direct path touches no work memory and needs no initialized lookup
table. Entering the continuation has so far cost at most 2n+6.

## General continuation

**Representation.** Slots 121–177 reread the complete input. For a
compact literal take its word. For an extended literal skip the escape
and take its payload words, including continuation flags. Clear just the
first sign bit. Canonical encoding and the distinction between one and at
least two words make these bit strings identical exactly for equal names.
A binary trie reading all 32 bits of each word, least significant first,
stores the first-occurrence number at a terminal cell separate from both
children. One key may be a prefix of another. The trie assigns 1,…,k
bijectively to the used names. Copying a valuation along this bijection
preserves every signed literal, each disjunction and the conjunction.
The normalized tape uses at most t cells. It includes one zero per clause.

**Search.** Slots 178–209 build the ten literal masks and begin at depth
5. At each visit the 32 columns now vary the first five *distinct* names
in first-occurrence order. Any unused columns merely duplicate values.
Names 6 through depth use stored assignment bits. The unassigned tail
uses true in the lower half and accepts both signs in the upper half.
OR then AND again gives a lower set of real completions and an upper
set containing the columns of all possible completions. A surviving
lower bit proves SAT. No upper bit proves the current branch inconsistent.
At full depth the two halves agree. Thus a remaining ambiguous node always
has another name to branch on. The false and true choices are disjoint
and cover its completions. Induction on the remaining number of names
proves correctness and completeness. Slots 246–254 remove trailing true
decisions, then flip the deepest remaining false decision. This is exactly
false-first depth-first traversal without revisiting a node. Exhaustion
at depth 5 proves UNSAT. All streams and trie paths are finite, and at
most N ≤ 2^(max(0,k−5)+1)−1 nodes can be visited.

**Space and precision.** Slots 0 through n−1 of work memory suffice for
the tape. Assigned tail bits have addresses n+id < 2n. The trie starts
at 2n and has at most 1+32t nodes of three cells each. After the trie,
the last table entry is at most 2n + 3(1+32t) + 11 = 26n+14. The
allocated address span is at most 26n+15 words, plus 25 registers and
fixed code. Every work read follows initialization. All addresses,
doubled identifiers, counters and masks fit the stated word width.
Bit shifts use counts 1, 3 or 31. No identifier is combined into an
unbounded integer by the decision program. Space counts RAM words.
In bits this general ledger gives O(n log(n+2)) as word width grows.

**Time.** Let N count visits, zero on a direct execution. A conservative
bound for the complete solver is

    T ≤ 52 + 132n + (17t+16)N.

In the continuation, initialization takes 13 instructions. Charge up to
10 for entering a literal, up to 2 + 32·15 + 5 per payload word for
144–165 and up to 12 for 166–177. Delimiters are cheaper. This covers
the parse by 509t. The table and initial depth cost 32. Each visit uses
three initialization instructions and at most 15 per tape entry. It
then uses up to six more at 240–245. Every iteration through 246–254
costs at most seven. A pop corresponds to a visited true child, a flip
to a visited false child, and an exit to the root. Together there are
at most N such iterations. Output and halt cost two. Including the
first pass gives at most 53 + 517t + (15t+16)N for t ≥ 1, within the
displayed bound. This exponential term remains the main research gap.

## Equivalence and evidence

[Python](solver.py) and [C++17](solver.cpp) with its [shared search](search.hpp) implement the same sequence
of states as the [interpreter](vm.py) at word, trie, clause and node
boundaries. In C++ the truth columns are generated from assignments.
Python and the listing use the explicit five constants. Native byte reads
assemble the same little-endian word as Python. The native trie uses node
indices, corresponding to the listing's addresses 2n+3·index, with
zero reserved for a missing child. Root index zero is never linked as a
child. Both tapes and the depth prefix therefore agree by induction on
the parsed tokens. At every search visit, identical masks select the same
return, descent, pop or flip. This is a written equivalence argument
for valid inputs within host resource limits. Host runtimes, validation
adapters and test instrumentation are separate from RAM instructions.
The compiler, trie translation and full listing are not verified in Lean.

Run from the repository root with Python 3.10+ and g++ supporting C++17.

```sh
python3 -m research.word.program | diff - research/word/listing.txt
python3 -m research.word.check --quick --sanitize
python3 -m research.word.check | diff - research/word/tests.txt
python3 -m research.word.bench | diff - research/word/bench.csv
python3 -m research.word.vm < instance.bin
python3 -m research.word.solver < instance.bin
g++ -std=c++17 -O3 research/word/solver.cpp -o /tmp/word-sat
/tmp/word-sat < instance.bin
```

The [full test](check.py) covers all ordered streams of up to five words
over names 1–6, all subsets of the 16 full-width signed clauses on names
1–4, seeded sparse examples, named families and long trie prefixes.
It checks a separate exhaustive assignment oracle and a separate oracle
for direct eligibility. The 98,504 valid records include 96,770 direct
decisions and 1,734 continuations. All 255 instruction slots were reached.
Twelve malformed records were rejected by both checking adapters. The
suite heavily samples small formulas. Its mix is unsuitable for estimating
a random input's likelihood of meeting the budget.

**Adversarial test.** For d ≥ 1 with k = 5+d compact, introduce the
names by the tautology (1,−1,2,…,k). Add (−k), all clauses (i,k) for
5 ≤ i < k and optionally (k). Without (k) this is SAT. With it the
formula is UNSAT. Identifying 5 with k loses the model, and the first
five names contain no contradiction. At every depth short of k, the
lower assignment violates (−k) and the upper relaxation admits a column.
At full depth the SAT variant first succeeds when the earlier tail
bits are true and the last is false. The resulting N is 2^(d+1)−2 for
SAT and 2^(d+1)−1 for UNSAT. The benchmark records both outcomes,
including the time spent before branching. This targets this particular
ordering. It is also an opportunity for a stronger direct test.
