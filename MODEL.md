# Problem and cost conventions

## General decision problem

The chosen SAT language is **unrestricted CNF-SAT**. A variable has two truth
values. A positive literal has the value of its variable, a negative one its
complement. A clause is a disjunction, and a formula a conjunction of clauses.
Decide whether at least one assignment makes the formula true. An empty
conjunction is true and an empty disjunction false. Order, repetitions,
tautologies, unused variables and unbounded clause widths are allowed.

This is an NP-complete formulation. For arbitrary Boolean circuits over
AND, OR and NOT, introduce a fresh variable per gate, assert equivalence
to its operation using constant-size clauses and assert the output.
For example z = (x AND y) uses (¬z ∨ x), (¬z ∨ y), (z ∨ ¬x ∨ ¬y).
The OR rule is dual and NOT uses (z ∨ x), (¬z ∨ ¬x). Evaluating in topological
order gives a unique extension, and conversely the clauses force those values.
This is a polynomial reduction. Its encoding and conversion are not included
for free in a claim about raw circuit inputs. The executable interface is CNF.
See [Cook's official statement, §2](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf).

## Byte encoding

Use a strict ASCII DIMACS CNF profile. **n counts every byte** of the file,
including separators, comments and line endings, before parsing. No padding is
required or credited to a smaller instance. Specify bit length as 8n when
comparing to bit bounds. A bound of 2 per byte is distinct from 2 per bit.

* Lines are separated by LF, with optional final LF. ASCII horizontal tab,
  vertical tab, form feed, CR and space are whitespace within lines.
  Ignore blank lines and lines whose first non-whitespace byte is `c`.
* The first remaining line has exactly four tokens `p cnf V M`.
  V and M are nonnegative decimal integers. There is no sign or fixed digit
  limit on either. Leading zeros are allowed.
* Remaining tokens are positive decimal identifiers at most V, optionally
  preceded by a minus sign, and the exact token `0` to end each clause.
  A numeral for a variable starts with 1 through 9. Clauses may cross lines
  or share a line. There must be exactly M terminated clauses and no residue.
  The empty formula is represented by a header with M = 0.

Binary files with non-ASCII bytes are outside the profile. The encoding
allows arbitrarily sparse identifiers. A solver may not allocate V slots on
the assumption V <= n. Replacing names by zero-based indices in order of
first occurrence preserves equality and every literal's sign. If k distinct
names occur, k <= the number L of literal occurrences <= n. An assignment to
the k names always extends to all declared variables by setting unused ones
false. Conversely restrictions preserve every clause.

## Target machine

Use a uniform deterministic scalar word RAM with read-only input, a fixed
finite program and a fixed finite register set. The byte length n is supplied
in a register. Input is an array of n byte cells. Work cells and registers
hold w = ceil(log2(256(n+2))) bits. Work storage starts empty, requires
explicit initialization and must fit the address space. Count space in
words and separately report bits. Count one step per instruction below.

* Load one byte or one work word by register address, or store one work
  word. Index calculation is separate. No free scan, slice, copy or clearing.
* Move a register or a fixed program literal, add, subtract, compare two words,
  apply one bitwise Boolean operation, or shift one word by a legal amount.
  Each writes one register. Arithmetic is modulo 2^w. Exact operations
  must avoid overflow or explicitly implement extra limbs.
* Conditional branch on a register, jump, output a decision bit, or halt.
  No combined test-and-load, random bits, free tables or bulk operations.

Every input-dependent allocation, data structure, multiplication, division,
sort, large counter, parse, lookup and I/O transfer must be implemented and
charged. This abstract machine counts instructions, not seconds, system calls
or lines of source. Its word operations have polynomial Turing simulations.
At most linear time on it would therefore imply P = NP via SAT. The converse
does not follow. No constant-cost claim follows from wall-clock timings.
A counterexample using *fewer* charged events than instructions can disprove
the target for a specified implementation. It cannot establish a time upper
bound. Any switch of model or encoding needs a new, explicit comparison.

## Limits of known arguments

[Fortnow, Lipton, van Melkebeek and Viglas](https://pages.cs.wisc.edu/~dieter/Research/sat-ts.html)
prove time-space tradeoffs that constrain small-space algorithms.
Their sublinear space hypothesis cannot simply be applied to an allowance
of linear working space. Likewise, lower bounds for one representation,
branch order or proof system do not exclude arbitrary deterministic SAT
algorithms.
