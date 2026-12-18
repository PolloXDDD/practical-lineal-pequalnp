# Cancelling two distant uses of a parameter in a tree-like ER proof

The [ordinary grammar](README.md) solves the following family by branching
on d guard variables. The [extension compiler](ring.py) instead introduces
three fresh variables for each of d pairs of wires. It decides both outcomes,
and on UNSAT it constructs the definitions and a tree-like resolution
refutation in O(n) time and words. The emitted clauses even have bounded
width. Constants here are for a structural bound. The general 2n+10
instruction target remains open.

## Input and recognition

Take a cycle of 2d distinct wires xᵢ for d ≥ 2, with subscripts modulo 2d.
Each edge has a parameter zᵢ and a bit bᵢ. Parameters are disjoint from the
wires, may otherwise repeat, and satisfy zᵢ = zᵢ₊d. The constraint is

    xᵢ XOR xᵢ₊₁ XOR zᵢ = bᵢ.

Encode it by the four clauses excluding exactly the four wrong tuples.
Each tuple is given by the negativity bits of its clause, in wire, next
wire, parameter order. Within a quartet any clause order works. The
quartets must follow the cycle. The input supplies no assignment, gate
names or witness of either outcome.

The recognizer checks length, each triple of names and the eight-bit
occupancy mask of the forbidden tuples. Only 0x69 and 0x96 pass. It also
checks consecutive and closing endpoints, distinct wires and disjoint
label names using indexed arrays, together with the period of the
parameter names. Anything else gives OUTSIDE. The general solver can
still decide such an input. All passes include the ordinary DIMACS parse.

## Decision and the search it replaces

XOR all equations. Each wire occurs twice and every parameter occurs
an even number of times. Therefore an odd XOR of the bᵢ refutes every
assignment. For even XOR, set every parameter and the first wire false,
then propagate around the cycle. The closing equality follows from even
parity. This gives a concrete model and a linear decision algorithm.

In [parity(d)](families.py), the first d parameter names are distinct.
Every variable occurs in both signs more than twice. In each quartet,
the pairwise weight graph contains all sign pairs between any two
positions, forcing every literal to half weight. The third position of
each quartet is selected as a guard on its first appearance. Under
each guard assignment the residual instance on the wires is a cycle
of binary equalities and disequalities of odd total bias in the UNSAT
case. Removing any single edge group leaves a satisfiable path. Hence
every branch refutation must use every edge group. Its lifted proof
retains every falsified guard literal until that guard is explicitly
resolved. At an internal node the remaining guards have the same false
sign in both child proofs, so none of them disappears either. This
accounts for all 2^d leaf trials in the unextended program.

## A bounded collection of local productions

For i from 0 to d−1 introduce three consecutive OR extensions

    aᵢ = xᵢ OR xᵢ₊d
    cᵢ = (−xᵢ) OR (−xᵢ₊d)
    eᵢ = (−aᵢ) OR (−cᵢ).

Each equation p = u OR v contributes (−p OR u OR v), (p OR −u) and
(p OR −v). References are strictly earlier than p. Any original assignment
extends uniquely to these variables. In particular eᵢ says the two wires
are equal. Subtracting the two paired parity equations in the binary
field gives

    eᵢ XOR eᵢ₊₁ = bᵢ XOR bᵢ₊d.

Here e_d stands for e₀ because swapping a pair preserves equality.
The compiler proves each needed signed implication by resolution from
its two quartets and the six local gate definitions. There are 26
available clauses with 11 distinct variables. The two equality variables
are treated as endpoints.

To derive (−s OR t), falsify these two literals. Recursively split on
the remaining nine variables. A violated axiom at any point gives the
corresponding leaf. On returning from a split, if either child clause
omits the pivot, keep just that child. Otherwise resolve the two results.
Induction shows the returned clause is false under the current partial
assignment. No full counterexample exists by the displayed parity
identity. At the root the result is a subclause of (−s OR t), and both
literals are necessary. Choose either possible equality value at the
first pair, fix the common parameter, and use the two equations to set
the next pair. Thus both endpoint values occur locally, excluding a
unit or empty conclusion. This works even for the closing pair and d=2.

The local enumeration uses at most 512 leaves and 511 inferences with
width at most 11. The bound is constant because the neighborhood has
fixed size. No truth-table operation is charged as one SAT primitive.
Only one traversal per starting sign is needed. Along each path resolve
successive implications on their shared signed endpoint. For odd XOR
the two paths produce opposite units on e₀. Their single resolution
closes the tree. Reusing a gate definition as an axiom is permitted.
Every derived line is consumed once. There are 3d fresh gates, 9d
defining clauses, at most 1024d leaves and at most 1024d−1 resolution
steps. The checker recomputes every extension clause, checks freshness
and replays the [ordinary resolution verifier](verify.py). Verification
does not trust the recognizer or XOR calculation.

## Evidence and next question

Run `python3 -m research.grammar.check_ring` from the root. The recorded
[results](ring.txt) cover every bias string for d = 2,3,4 with either
distinct first-half labels or a single shared label, shuffled sign
quartets and permuted wire names. All 672 certificates or valuations
passed. Independent truth tables cover d ≤ 3. Additional controls reject
four broken rings and three invalid gate references. The compiler is a
separate Python research implementation.

| d | Original trials, UNSAT | Original resolution steps | ER gates | ER resolution steps |
|---:|---:|---:|---:|---:|
| 4 | 16 | 255 | 12 | 183 |
| 8 | 256 | 8,191 | 24 | 367 |
| 12 | 4,096 | 196,607 | 36 | 551 |
| 512 | 2^512 by the argument above | unmeasured | 1,536 | 23,551 |

The d=8 ER count is checked separately in the script. Observed maximum
width was four on the recorded UNSAT scaling examples. The unextended
program is only one deterministic proof search. The experiment
establishes a faster search on this family without making a lower-bound
claim for other resolution proof systems. An open question is whether
similarly small collections of local productions can be discovered
automatically when distant parameter occurrences have arbitrary order
and no supplied pairing.
