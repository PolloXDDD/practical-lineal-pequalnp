# Why two instructions per input byte fail on the scalar RAM

**Result for the [specified machine](../../MODEL.md).** Every correct
deterministic decision program with a fixed finite number of registers and
a fixed finite code size exceeds `2n + 10` on some valid input. The argument
applies even to Horn formulas of width at most two. It uses no space bound.
It leaves open larger time constants, other machine models and P versus NP.

The [Lean proof](../../formal/Ram.lean) checks the machine argument for a
general decision language. [Budget.lean](../../formal/Budget.lean) applies
it to a family with two clauses, using decimal bytes and the CNF semantics
in [Search.lean](../../formal/Search.lean). The all-length implication chains
below are a separate mathematical refinement with executable finite tests.

## Accounting for a single execution

Let **R** bound the number of initial register values, and let **P** be a
positive upper bound on the number of straight-line instruction slots.
For instance, take the length of the fixed program, counting instructions.
A position of an input x is **sensitive** if some other valid input of the
same byte length, equal to x except at that position, requires the opposite
answer. Fix any set of s distinct sensitive positions of x.

1. The program must read all s positions on x. If it skips position i, run
   it on the corresponding change. The lengths coincide, so the initial
   states coincide. At each read the address is unchanged and the same byte
   arrives. Determinism gives the same trace and answer, a contradiction.
   This reasoning allows adaptive reads, random access and early exits.
2. A read uses an address already present in a register. At most R distinct
   values were present at the start. Input loads may introduce addresses
   from 0 through 255. Of the s distinct required addresses, at least
   s − R − 256 must therefore come from other instructions. Each such
   instruction produces at most one new register value. The charge is for
   producing each address, including by a work load if applicable. Reusing
   the result as data does not invalidate this count.
3. Let q count input reads and ordinary noncontrol instructions, j count
   jumps and conditional branches. Then q ≥ 2s − R − 256. A run contains
   at most j + 1 segments of consecutive noncontrol instructions. Each
   segment has length at most P because the program counter advances
   without wraparound. Thus q ≤ (j + 1)P. A conditional branch that falls
   through still counts. The analysis grants a free final decision.

Combining these facts for the time T spent on x gives

$$
2s(P+1) \le (T+1)P + (R+256)(P+1).
$$

In particular, writing $Q=\max(0,2s-R-256)$ gives
$T\ge Q+\lceil Q/P\rceil-1$. The code may be unrolled by an arbitrarily
large **fixed** factor. This can make the penalty small, but cannot make
its asymptotic coefficient zero. Each program gets its own counterexample.

### Scope of the machine proof

[Byte.lean](../../formal/Byte.lean) and [Ram.lean](../../formal/Ram.lean)
use zero-based input addresses and a conservative enlargement of the
scalar model. Every instruction can inspect the entire *internal* state
and do arbitrary deterministic work subject to the following effects.

| Operation | Input visible | New register values | Next instruction |
|---|---|---|---|
| Byte read | One byte at a register address | Only this byte | Following slot |
| Local operation | None | At most one | Following slot |
| Control transfer | None | None | Any slot |
| Stop | None | None | Free final bit |

Whole-register moves, constants, comparisons, bit operations, shifts,
arithmetic and work reads fall in the second row. A store also fits that
row, with no fresh register value required. Work memory, address limits
and the precise arithmetic rules can be carried in the internal state.
The relaxation allows unbounded natural numbers and hidden state, even a
different local operation for each state. It uses these permissions only
to make a lower bound harder to prove. The initial state depends only on
the length. The read-only input is separate from work storage. A read
beyond the end returns zero, which cannot reveal a difference between
equal-length valid files.

The finite counter range is 0 through P, permitting P as an end marker.
The controller records no free address from the program counter. A correct
scalar program satisfies these rules with its usual fall-through order.
In particular, a read has no free postincrement, address displacement,
loop, arithmetic or masking operation. A branch cannot write a link
register as an extra effect. Machines that can read several bytes as one
word, use a free changing address source, have implicit repeated execution
or fold address changes into reads require a different argument. So would
a nonuniform code length growing with n. Restricting the numerator to the
input length in **bits** also changes the target.

Lean's `execute` uses one unit of fuel for each action including a final
stop. `SolvesIn` supplies the proposed budget plus one, so the stop costs
nothing. `replay` proves the deterministic simulation, `sensitiveIn` forces
the probes, `account` proves the address and control invariants, and
`two_charges` converts distinct addresses to counts. `obstructionIn` gives
the displayed inequality with an arbitrary time budget in place of T.
No instruction is charged twice. No bound on the number of *uses* of a
loaded byte is assumed.

**A limitation of this method.** In the enlarged semantics, one can
introduce address i by a local operation, then read it and append the byte
to an unrestricted internal record. Do this in order, taking one jump to
reset the program counter whenever P ordinary actions have elapsed and
another action is needed. For n positive, this takes
$2n+\lceil 2n/P\rceil-1$ charged steps. The free stop in that relaxation
can be an arbitrary Boolean function of the record. This observation
explains the leading coefficient of the bound. That free function would
be impermissible as a primitive in a SAT algorithm on the actual machine.

## Two clauses suffice

For $d\ge1$, write V as d nines and a as d ones. Use the following profile,
including each shown line ending. In the second line there are d positive
occurrences, each followed by a space.

```text
p cnf V 2
a a ... a 0
-a 0
```

The positive clause forces a true, and its negative unit forces a false.
Changing any one digit in any positive occurrence from 1 to 2 makes a
different permitted variable available to satisfy the clause. Therefore
$s\ge d^2$ while $n=d^2+3d+15$. The coefficient forced by the inequality
along this sequence approaches at least $2+2/P$. In particular it defeats
any budget $2n+b$ with fixed finite b. V may greatly exceed the word range,
as allowed by the encoding. These names must be compared as strings or
processed with properly charged arithmetic. The decision argument never
allocates V cells.

## Refinement for every length using short Horn clauses

Repeated literals and very wide clauses are dispensable. Take d variables
$x_1,\ldots,x_d$. Start each identifier with d digits, all 1 except for
a single 2 in the position corresponding to the variable. Append $r_i$
extra digits 1 to identifier i, where $0\le r_i\le3$. Distinct identifiers
of equal length differ in at least two positions. Set V to d + 3 nines,
and M to d + 1. Emit the following clauses in order.

$$
(x_1),\quad (\neg x_i\lor x_{i+1})\quad(1\le i<d),\quad (\neg x_d).
$$

Use single spaces, one clause per line, and choose whether to end the last
line in LF. The 69-byte version with no final LF is

```text
p cnf 9999999 5
2111 0
-2111 1211 0
-1211 1121 0
-1121 1112 0
-1112 0
```

These Horn formulas have no duplicate clauses or repeated literals in a
clause. Each variable occurs once positively and once negatively. The
first unit and the implications force all true, contradicting the final
unit. Deleting either unit allows a uniform assignment, and deleting an
implication allows a true prefix ending there followed by a false suffix.
Thus they are minimally unsatisfiable under clause deletion.

Every digit in every literal occurrence is sensitive. Change that digit to
3 to get a fresh variable y. For a positive occurrence of $x_i$, set y
true and set precisely the original variables with index less than i
true. For a negative occurrence, set y false and set precisely those with
index at most i true. The changed clause holds thanks to y and all
unchanged clauses hold by construction. The same proof works for any
different replacement digit preserving the numeral syntax, since two
equal-length original identifiers have Hamming distance at least two.

Let $\delta$ be the decimal digit count of d + 1, and $e\in\{0,1\}$ mark
the optional final LF. Counting every byte gives

$$
s=2d^2+2\sum_i r_i,\quad n=s+6d+12+\delta+e.
$$

Here s counts only the designated sensitive positions. The header has
$d+11+\delta$ bytes. Apart from the digits in identifiers, the clauses
use d minus signs, 2d spaces, d + 1 zero terminators and d + e line
endings. This gives the stated count.

Put $B(d)=2d^2+6d+12+\delta$. Every length from $B(d)$ through
$B(d)+6d+1$ occurs, since the sum of the extensions can be any integer
from 0 to 3d and e selects the parity. For $d\ge4$ we have
$B(d+1)-B(d)\le4d+9\le6d+2$. Therefore every $n\ge B(4)=69$ occurs.
Since $\delta\le d$ and $d\le\sqrt{n/2}$, at most
$7\sqrt{n/2}+13$ bytes were omitted from the sensitive set. It follows
for the worst-case runtime of any fixed correct program that

$$
\liminf_{n\to\infty} T(n)/n \ge 2+2/P.
$$

This lower bound is already present on an easy family. It is about
representation and instruction costs, independent of the intrinsic
complexity of unrestricted Boolean search.

### Explicit counterexample size

For R and P as above, put $C=R+256$, $d=4P+C$ and choose no extensions or
final LF. The amount by which the necessary inequality would fail at
budget $2n+10$ is

$$
4d^2 - C(P+1) - P(12d+35+2\delta)
\ge (2P+4C)d-C(P+1)-35P
\ge (C-35)P + 4C^2-C > 0.
$$

For example, with 32 initial registers and 128 instruction slots, d = 800
gives n = 1,284,815 and s = 1,280,000. The lower bound is 2,579,709 steps
against a budget of 2,569,640. These are arithmetic consequences of the
model, independent of wall-clock timings.

## Reproduction and attempted counterexamples

Run in this directory with Python 3.10 or newer, assertions enabled.

```sh
python3 chains.py | diff -u chains.txt -
python3 chains.py --emit 69
```

The [recorded output](chains.txt) uses CPython 3.12.14, no dependencies
and no randomness. [The script](chains.py) parses the generated bytes
separately, counts positions and checks both outcomes.

* For the eight unextended lengths from d = 1 through 8, independent truth
  tables verify the base formulas, all 44 single-clause deletions and all
  3,600 individual syntactically permitted digit changes in identifiers.
* For each of the 305 lengths from 69 through 373, truth tables verify the
  base formula, and direct assignments verify 48,408 changes to 3.
* A negative control uses names 11 and 12. Changing 11 to 12 in the first
  unit of the two-variable chain leaves opposite units. This refutes a
  claim that *any* new digit must work for arbitrary name assignments.
* Larger sizes in the table use formulas for counts. No large input or
  timing measurement is inferred from those rows.

The proof of the general bounds is independent of these finite checks.
