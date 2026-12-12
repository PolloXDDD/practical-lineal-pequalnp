# A complete instruction ledger

[prefix.ram](prefix.ram) is a fixed 258-instruction program with 57
registers implementing the [reference search](../README.md) directly on
[encoded bytes](../../MODEL.md). The cost of a run is the sum of visits
to its individual instructions. It is exponential in the worst case as
a function of the number of variables. The [tight byte-length
analysis](../COST.md#worst-time-at-a-fixed-byte-length) is specific to this algorithm.

~~~sh
python3 -m reference.ram.bench | diff -u reference/results/ram.csv -
printf 'p cnf 0 0' | python3 -m reference.ram.bench --stdin
printf 'p cnf 0 0' | python3 -m reference.ram.bench --by-pc
~~~

`--stdin` reports totals and counts for each opcode. `--by-pc` gives
the instruction and number of executions at each zero-based program
address, including zero counts. [The 38 recorded runs](../results/ram.csv)
use `parameter` for the number of variables in the search families or
the identifier width in [Sensitive.lean](../../formal/Sensitive.lean).
The digest covers the exact input bytes. For example, the 67-byte
`dense` pair at $k=12$ gives

| Decision | Nodes | Literal visits | Work words | Steps | $2n+10$ |
|---|---:|---:|---:|---:|---:|
| UNSAT | 4,097 | 36,919 | 179 | 626,913 | 144 |
| SAT | 4,098 | 36,924 | 179 | 627,011 | 144 |

## Semantics

[The interpreter](machine.py) uses the following subset of
[Scalar.lean](../../formal/Scalar.lean). Each source instruction costs
one step, including a conditional branch that falls through. Labels,
comments and blank lines are assembly syntax. No generated entries,
tables or input-dependent constants are loaded at assembly time.

| Source | Effect |
|---|---|
| `copy x y` | ALU copy from register y. A nonnegative decimal literal is encoded as an immediate copy, reported as `imm` |
| `read x a` | Read one input byte into x from the address in a |
| `load x a`, `store a x` | Load one initialized work word or store one work word |
| `eq`, `lt`, `le` | Compare two unsigned register values, producing 0 or 1 |
| `add`, `sub`, `and`, `shl`, `shr` | Compute one binary ALU operation on two registers, writing one register |
| `bz x L`, `bnz x L` | Branch on zero or nonzero to a fixed label |
| `jump L` | Unconditional transfer to a fixed label |
| `out x`, `halt` | Emit one bit, then stop in a separate step |

For $w=\lceil\log_2(256(n+2))\rceil$, registers and work words are
unsigned $w$-bit quantities. The supplied length is in `n`, all other
registers start at zero, and work cells are initially absent. Uninitialized
loads and reads outside the input fail. The interpreter masks modular
arithmetic and checks shift sizes, output multiplicity and bit range.
Each operation uses the old source values even if the destination
coincides with a source.

The Python dictionary is a simulator for individually addressed work
cells. The instruction histogram, event counters, reconstruction of the
formula after halt, checks, hashes and reporting are external observations.
None is readable by the program or required for its decision. Only the
scalar instructions, including its actual output and halt, are the
object of the cost claim. The malformed convention sets the internal
`bad` register and emits 0. The diagnostic output `INVALID` is inferred
from this register by the observer. Valid UNSAT also emits 0 with `bad`
still zero.

## Parsing and memory invariants

1. At `lex`, `pos` is the first unprocessed byte or $n$. The `first`
   flag indicates the absence of a preceding token since the last LF.
   Only then can `c` start a comment. LF resets this flag and either
   ends the four-token header, rejects an incomplete header or leaves
   the current before-header or body phase unchanged. Whitespace is
   space or bytes 9 through 13, with LF handled separately. Scanning a
   word leaves `pos` at the separator or EOF. Every accepted token is
   checked for exact ASCII content by its handler, including all bytes
   skipped over during word scanning. Comments check the 127 limit
   directly. Thus non-ASCII data cannot be accepted.
2. Header phases 0–3 require `p`, `cnf` and two nonempty decimal
   fields, respectively. Phase 4 permits only the end of that line,
   including an EOF after the header. Phase 5 accepts body tokens. The
   variable bound is a slice of the original input from the first
   nonzero digit. An all-zero field gives width zero and admits no
   variables. For a literal of the same width, `compare` stays set
   exactly while the current prefix ties the bound. A larger next digit
   rejects, and a smaller one discharges further comparisons. A strictly
   shorter nonempty magnitude needs no digit comparison. `0` is a clause
   terminator only when it is the whole word. The minus case rejects an
   empty magnitude and a leading zero. All magnitude digits are validated.
3. For the declared clause count, a shift by three, doubling, and two
   additions compute $10a+b$ for digit $b$. Each previous accumulator
   satisfies $a\le n$, so intermediate results are at most $10n+9$.
   A larger-than-$n$ count can be rejected immediately since each clause
   needs a separate terminator byte. The only other shift is right by
   one, and $w\ge9$.
4. The decimal trie starts at $2n$. Each node is eleven consecutive
   cells, ten digit links and one terminal identifier, initialized by
   eleven explicit stores. A zero link means absent. Each insertion
   allocates at most one node per digit. Every new terminal identifier
   is the next positive counter `k`. This directly indexes the ten
   possible children instead of walking the host sibling lists, with
   identical name and sign semantics. A literal with identifier $j$ and
   sign $s$ (1 for positive) becomes $2j+s\le2n+1$.
5. Work addresses below $n$ hold the formula. Initially `slot` is 0
   and `free` is 1. Completed clauses occupy $[0,\texttt{slot})$.
   The current clause's literal words run from `slot+1` up to `free`
   excluded. A terminator writes `free` into `slot` as the next
   boundary, advances `slot` to `free` and increments `free`. Thus
   consecutive boundaries differing by one encode an empty clause.
   At EOF, `free = slot+1` excludes leftover literals, and `actual`
   must equal the header count. Each body token consumes one word,
   and the nonempty header uses more than the single reserved position,
   so these writes stay below $n$ even on rejected inputs.
6. A node initializes `pending` and starts at the first clause. The
   boundary of the completed formula is `slot`. Each header supplies
   the next boundary and each literal decodes as index $j-1$ and sign
   $s$. `unknown` records the presence of an unassigned literal. A
   true assigned literal skips the rest of its clause. A clause ending
   without success either sets `pending` or starts backtracking. The
   interval $[n,2n)$ stores the prefix. Descent writes 0 before increasing
   depth. Backtracking decrements depth before reading that initialized
   bit, skips 1 bits and reenters at the nearest 0 after replacing it by
   1. No stale bit outside the prefix is consulted. These are the
   [same scan and traversal](../COST.md#iteration-pruning-and-exact-events)
   as in both host programs.

For a valid input let $t$ count the distinct nonempty digit prefixes in
the trie, and $D$ the greatest decision depth reached. Exactly
$m+\ell+D+11(t+1)$ work words are initialized. No work word is ever
freed, so this is also the peak. The formula uses at most $n$ words,
$D\le k\le n$ and $t\le n$. On any run the highest one-past trie pointer
is at most $2n+11(n+1)=13n+11$. This proves the address and space bounds
also for partially read malformed inputs. All arithmetic on addresses,
counters and digit values fits without wrap, since
$13n+11<256(n+2)\le2^w$ and all fixed literals are at most 128.
Subtractions occur in ordered ranges. The program uses at most $13n+11$
work words or $(13n+11)w$ work bits, plus 57 register words and fixed
control and output state. Input occupies another $8n$ read-only bits.
A single long used identifier can require linearly many trie words.

## Instruction bound

Cut each execution at the labels below. A segment includes its first
instruction and stops just before the next cut, or includes the final halt.
The entry segment starts at program address 0. In the control-flow graph
with edges into these labels cut, every path is finite. `path_costs`
checks for residual cycles and computes one plus the maximum remaining
length of all non-cut successors, with both outcomes of every branch.
This allows infeasible paths, which is safe for an upper bound.

| Segment start | Maximum instructions | Upper bound on visits |
|---|---:|---:|
| entry | 23 | 1 |
| root_init | 4 | 11 |
| lex | 18 | $n+1$ |
| scan_word | 32 | $n$ |
| comment | 17 | $n$ |
| bound_digit | 16 | $n$ |
| count_digit | 17 | $n$ |
| name_digit | 30 | $n$ |
| trie_init | 19 | $11n$ |
| node | 2 | $N$ |
| next_clause | 7 | $C+N$ |
| next_literal | 15 | $L+C$ |
| backtrack | 8 | $N$ |

Consecutive visits to `lex` advance `pos`. The word and comment loops
each consume one byte per iteration. Each parsed digit belongs to one
field or name and can create at most one trie node. The clause loop has
at most one extra boundary test per node and the literal loop at most
one per clause. Each positive-depth backtrack test pops a previously
entered child. There are at most $N-1$ such children, including right
children entered by flips, and at most one final zero-depth test.
Rejected files never reach the search. The parsing bounds and the finite
search tree together prove termination.

Multiplying the last two columns and summing charges **all instructions**
including every execution of the branch, store, output and halt opcodes.

$$
T\le85+339n+17N+22C+15L .
$$

The exact per-input total uses the histogram, not these upper bounds.

## Checks

~~~sh
python3 -m reference.ram.check --lean | diff -u reference/results/ram-check.txt -
~~~

The [recorded check](../results/ram-check.txt) covers 15,654 records,
including every static instruction address at least once. These are 31
[short fixtures](check.py), the full lexical corpus, all ordered lists
of up to three width-0–2 clauses on 0–2 declared variables, the first
250 seeded random inputs, both answers of `full` at 1–9 and `star` at
3–9, and both answers of `dense` at 2–10 with 0–3 extra bytes each.
Each result checks the independent parse, a truth table on valid inputs,
host events, the cut visit limits and bounds. The digest includes the
length-prefixed input, status, work words, events and full program-counter
histogram for each case.

[lean.py](lean.py) rebuilds the scalar interpreter dependencies and
translates the fixed listing one tuple at a time into a typed
`Scalar.Program 57 258`. For the 31 fixtures, `Scalar.decideBytes`
returned the expected bit with exactly the recorded fuel and returned
`none` with one less. This is an executable comparison. It is separate
from the [kernel-checked obstruction for all scalar programs](../../formal/Scalar.lean).
Coverage of addresses does not guarantee coverage of all paths, sizes
or machine states.
