# Lean 4 verification

Use the pinned Lean 4 toolchain in this directory. The proofs import only the
standard `Init` environment and local files. From the repository root, run
`python3 formal/check.py` to rebuild into a temporary directory and audit
each public theorem. This checks the search, word tests, signed substitutions and a model-specific
result about the byte machine. The general polynomial-time goal is open.

For a manual build of the search modules only, run

```sh
cd formal
export LEAN_PATH=.
lean -o Search.olean Search.lean
lean -o Counts.olean Counts.lean
lean -o Family.olean Family.lean
lean -o Last.olean Last.lean
```

In PowerShell replace `export LEAN_PATH=.` with `$env:LEAN_PATH='.'`.
Run the commands in order. Lean checks the proofs, and the final
`#print axioms` reports on the main theorems should each say
`does not depend on any axioms`. Generated object files are ignored.

## Search.lean

A literal is a pair of a natural-number identifier and a Boolean sign.
A clause is a finite list of literals and a CNF is a finite list of clauses.
An assignment is a total function from identifiers to Booleans. An occurrence
is satisfied by equality of the assigned Boolean and its sign. A clause must
contain some satisfied literal, and all the clauses of a formula must hold.
This covers the empty CNF, empty clauses, repetitions and tautologies.

For every CNF `f` and every `k` with all identifiers in `[0,k)`,
`decideCNF_correct` and `decideCNF_unsat` prove both answers equivalent to
their semantic definitions. No density, order, width or occurrence bound
besides finiteness and the explicit identifier range is assumed.
The key invariant is agreement of all completions on indices below the
current depth. An undecided prefix has slots remaining, and its completions
partition by the next bit. Structural recursion decreases the remaining slot
count at every descent. Clauses and formulas are scanned by list recursion.
False branches come first. A successful false branch skips the true branch.
A scan stops on a true literal or a conflicting clause at its respective level.

The definitions also accumulate search nodes, inspected clauses, inspected
literals and false-to-true flips. They describe mathematical events in this
algorithm, not Lean runtime, bit costs or CPU instruction counts. A functional
assignment update models overwriting one slot, without assuming that Lean's
function closures are constant-time arrays. This formalization starts at the
CNF data type. It does not assert a verified parser, a verified compiler
translation, linear-time SAT or a result on P versus NP.

## Counts.lean

`decideCNF_count` bounds every search on k slots. If N is the number of nodes,
C the number of inspected clauses, L the number of inspected literals and
F the number of flips, then

* N + 1 ≤ 2^(k+1)
* C ≤ N times the input clause count
* L ≤ N times the input literal count
* 2F + 1 ≤ N

These are event counts in the search, excluding parsing and renaming.

## Family.lean

`full_tree` proves an exact lower bound for every unsatisfiable formula whose
scan remains undecided on all prefixes shorter than k. In particular,
`hard n` has k = n+1 variables, one clause of all k positive literals in
ascending order, and contradictory units on the final variable.
`hard_range`, `hard_unsat` and `hard_full` prove validity, unsatisfiability,
N + 1 = 2^(k+1) and F + 1 = 2^k. This concerns the fixed search rule only.

## Last.lean

The same number of nodes and flips is attained on satisfiable formulas
with a unique assignment on the used variables. The leading positive clause
introduces variables in order. Implications from the last variable to each
earlier variable and a final unit forcing the last variable make the all-true
assignment the first successful leaf in the traversal, reached last.
`lastSat_full` combines the decision and counts.

## The byte machine

The [problem definition](../MODEL.md) counts every ASCII input byte, requires
an address in a register for each input load, and charges branches. Use the
following order after Search.lean for the other proof.

```sh
for module in Byte Ram Digits Sensitive Length Budget
do
    lean -o "$module.olean" "$module.lean" || exit 1
done
```

* [Byte.lean](Byte.lean) defines zero-based reads and a same-length, one-byte
  change reversing a decision.
* [Ram.lean](Ram.lean) permits a deterministic internal state of arbitrary
  complexity. The state starts as a function of length. It has no access to
  the input except by individual reads. Each read requires its address to
  be in the current register list and can introduce only the byte just read.
  A local instruction may introduce one arbitrary new value. A jump may
  change the program counter but cannot introduce a new value. The program
  counter lies in 0 through P and advances by one on each non-jump instruction.
  Stopping with an answer is free. This is a relaxation used **only for
  a lower bound**. The resource restrictions on ordinary arithmetic and
  memory in the target machine can only reduce its power. An instruction
  in the target with no new register value can be represented by a local
  instruction with a dummy value, or a jump if it is control flow.
* [Digits.lean](Digits.lean) defines a literal byte encoding of a two-clause
  fragment with nonzero decimal digits. The digit lists are most significant
  first. `permitted` checks the numeric range. A CNF uses the actual numeric
  identifiers and general semantics in Search.lean.
* [Sensitive.lean](Sensitive.lean) constructs distinct sensitive positions.
  For example, at d = 3 the file, including a final LF, is

  ```text
  p cnf 999 2
  111 111 111 0
  -111 0
  ```

  The positive clause forces the same variable that the negative unit forbids.
  Changing any one of its nine digits from 1 to 2 makes the clauses jointly
  satisfiable. In general there are d copies of a d-digit identifier.
* [Length.lean](Length.lean) proves the exact length n = d² + 3d + 15 and
  bounds every byte, including the header, spaces and newlines.
* [Budget.lean](Budget.lean) combines the counts. `DigitSAT.impossible`
  states directly that no machine in this model meets the decision and
  time requirements on **all encodings in the fragment**. It quantifies
  over every fixed register bound R and program bound P. In particular
  a solver required to handle every valid DIMACS file would have to handle
  this fragment. The proof neither assumes nor verifies a full parser.

To see the contradiction, write Q for reads plus local instructions and J
for jumps on the unchanged input. Deterministic replay requires every one
of the d² positions to be read. At most R initial values and 256 possible
bytes can supply their addresses without a local instruction. Thus

```text
2d² ≤ Q + R + 256
Q ≤ (J + 1)P
Q(P + 1) ≤ (Q + J + 1)P
```

If Q + J ≤ 2n + 10 then
`2d²(P + 1) ≤ (2n + 11)P + (R + 256)(P + 1)`. Substitution contradicts
this inequality for any d greater than `47P + (R + 256)(P + 1)`.
The factor 47 is a convenient sufficient bound, not an optimum. The +1 in
the Lean fuel allows a final stop after exactly the stated operation budget.

This proof depends on single-byte loads, separate register address generation
and explicit control transfer. A packed load, automatic address increment
or an uncharged program-counter wrap changes a premise. It gives no
obstruction to polynomial time or even to linear time with a larger constant.

## Slope.lean

[The stronger slope bound](Slope.lean) uses `Ram.SolvesIn` with any
worst-case time budget B(n). Add `lean -o Slope.olean Slope.lean` after
Budget.lean in a manual build. For P positive and integers c, q > 0
with c/q < 2(P+1)/P, `DigitSAT.slope` implies

```text
q B(n) > c n + b
n = d² + 3d + 15
d > (18c + b + q)P + q(R + 256)(P + 1)
```

Thus every constant offset fails for slope 2, even if the guarantee need
only hold for all sufficiently large n. `arbitrarilyLarge` and `beatsDouble`
give these statements with integer inequalities. The program length P is
fixed for a particular solver but can vary between solvers. The improvement
over slope 2 is not a fixed universal gap independent of P.

## Concrete finite programs

[Scalar.lean](Scalar.lean) interprets finite code on the exact width of
[MODEL.md](../MODEL.md). `Scalar.widthExact` proves the width is the least
integer w with 2^w ≥ 256(n+2). A `Program R P` has R registers and P code
slots. Arithmetic wraps at 2^w, the input length is in a designated register,
other registers start at zero and work cells require initialization.
Input reads, work loads and stores use addresses already in registers.
Comparison and branch are distinct instructions. Output and halt each
consume a step. An invalid operation or timeout fails to return a bit.
All moves, shifts, arithmetic and control transfers are explicit. The
interpreter includes some conveniences, such as immediate operands, that
preserve the address and instruction-count argument.

`Scalar.simulate` maps every successful execution to a trace of the relaxed
machine with the same answer. Its extra fuel unit permits a free final stop
in the relaxed interpreter. `Scalar.impossible` states the two-clause
contradiction for the concrete interpreter, with exactly 2n+10 units of
fuel. `Scalar.beatsDouble` transfers the arbitrary-offset statement.
The result holds regardless of the memory a program actually uses.
The interpreter describes a computational model. The cost of running
the Lean interpreter on a physical computer is a separate quantity.

[ScalarChecks.lean](ScalarChecks.lean) exercises the finite interpreter.
The examples include exact and insufficient fuel, bounds faults, uninitialized
memory, 10-bit arithmetic, indirect jumps, output discipline and a program
inspecting multiple bytes. These examples are additional tests. The proofs
in Scalar.lean hold for arbitrary programs and do not rely on the examples.

For a manual build, after Slope.lean run

```sh
lean -o Scalar.olean Scalar.lean
lean ScalarChecks.lean
```

## Every byte length, using only three small identifiers

[Compact.lean](Compact.lean) strengthens the result. At every n ≥ 21 there
is a two-clause file using only the variable 1, with a header bound of 111
or 1111 according to the parity of n. Its first clause has k+1 copies of
the positive literal 1. A final unit forces that variable false. For example,

```text
p cnf 111 2
1 1 1 1 0
-1 0
```

Changing any positive 1 to 2 makes the formula SAT. Changing any **space
between two of them** to a 1 joins the adjacent names into a legal positive
111 and also makes it SAT. Thus n−21 or more distinct addresses are
sensitive. The base file and all the alternatives are valid even with the
header bound and all identifiers fixed to this small range. The initial
register values and the entire byte alphabet together supply at most
12 distinct addresses without further register writes.

`Compact.lower` proves that a program with P instructions which is correct
even on this restricted input class at just this length needs a budget T
satisfying

```text
2n(P+1) ≤ (T+1)P + 54(P+1).
```

Hence by `Compact.impossibleAt`, the budget 2n+10 fails whenever
`2n > 65P+54`. For a fixed 128-instruction program this includes every
length n ≥ 4188. The claim concerns worst cases at each length. It is
independent of the number of available registers. As before, the input
interface is crucial. Build manually with `lean Compact.lean` after Scalar.

## General signed block search

[Blocks.lean](Blocks.lean) proves the following exact reduction. Pick a
block of variables, a member r, and a pattern on the block. Identify the
block with r so that it takes the pattern or its complement. If neither
choice works with the outside part of an existing model, the two changes
must each spoil a clause. Every outside literal of a spoiled clause was
false in that model, and at least one inside literal was true. The paired
exceptions pin those outside literals and two inside witnesses.

[BlockSearch.lean](BlockSearch.lean) constructs the exception lists,
drops inconsistent pin sets, and proves coverage. `weaker` allows a
certificate to replace a branch by a weaker condition. `Blocks.correct`
and `Blocks.unsat` prove the two decisions for **every finite CNF**,
every deterministic plan and every finite number of substitution rounds.
The reference search handles residual inputs at the cutoff, with a proved
variable bound. The general proof gives no polynomial time guarantee.
This version can materialize large lists of exceptions.

For a manual build after Search, run `lean -o Blocks.olean Blocks.lean`
and then `lean BlockSearch.lean`.

## WordBounds.lean

[WordBounds.lean](WordBounds.lean) proves the two tests used by the
[32-bit input program](../research/word/MODEL.md). Variables are numbered
from zero in Lean. The bit for a positive literal is true when its variable
is true. For each CNF, `lowerIff` identifies nonzero low bits with models
uniform from index 4 onward. `upperIff` identifies nonzero high bits with
satisfiability of the clauses entirely on indices 0 through 4. The theorem
`between` justifies both decisions and `exactSmall` proves that they cover
all inputs using only those indices. This proof concerns the mathematical
bit positions and CNF semantics. Encoding, instruction costs and the two
host implementations require separate checks.

## Dual.lean and DualCost.lean

[Dual](Dual.lean) checks the left-to-right two-register pass on arbitrary
decoded CNFs. [DualCost](DualCost.lean) constructs its absolute instruction
paths and proves the [direct-class guarantee](../research/dual/README.md).
The six-name classes include the earlier direct cases. The count covers
all occurrences and delimiters, the exact number of long-name words and
control through either halt or the transfer to general search. Relating the
path definitions to an operational semantics on raw bytes remains open.

## WalshLoss.lean

[WalshLoss](WalshLoss.lean) relates zero penalty to the SAT semantics,
bounds the change in clause loss in each direction under a bit flip,
and passes these bounds to conditional minima sharing an arbitrary
outside context. The optimizers may differ. Theorems `conditionalLift`
and `lift128` prove the unique recovery of the shifted difference from
a modular residue, including the 31-occurrence case. This is one step of
[the spectral algorithm](../research/walsh/solver.py). The construction
and transformation of the sparse spectrum still have written proofs.

## SignedProjection.lean and PairRepair.lean

[SignedProjection](SignedProjection.lean) proves the simultaneous
renaming rule, including a bound by the original number of occurrences
on how many exceptions it emits. [PairRepair](PairRepair.lean) gives
an exact test for a simultaneous flip on a set of up to two names.
[The research note](../research/blocks/PLAN.md) records scope and gaps.
