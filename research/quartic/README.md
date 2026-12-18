# A product of choices separates two kinds of proof

[CNF](case.cnf) · [equivalent inequalities](case.json) ·
[tree-like resolution proof](case.res) · [independent experiment](check.py) ·
[results](tests.txt)

**Result.** With four disjoint groups of four variables, demand a true
variable in every group and forbid every simultaneous choice of one per
group. This minimally unsatisfiable 4-CNF has 16 variables and 260 clauses.
The degree needed for a polynomial-calculus refutation in the encoding
below is exactly **seven**. A tree-like resolution proof uses 340 resolution
steps. With just one forbidden tuple missing, the assignment supported
on that tuple satisfies the whole formula.

On [the ordered binary encoding](../productbudget/README.md) the full
example takes 6,636 instructions against 10,410 available. Every single
negative deletion takes 9,832 against 10,370. A short input can certify
an omission by length after the tuples have been checked.

The degree theorem has a written proof and an executable check.
[Lean proofs](../productlean/README.md) cover the ordinary CNF decision,
the subcube obstruction and a support invariant with explicit hypotheses.
The full normal-form correspondence and constructive polynomial degree
upper bound remain to be formalized. We make no priority claim.

## An exact degree formula

Let G₁,…,G_g be disjoint groups of sizes 1 ≤ d₁ ≤ … ≤ d_g, g ≥ 1.
Write x_T for the squarefree product of the variables in T. Include

* a clause OR(Gᵢ) for every group, with polynomial Qᵢ = ∏_{v∈Gᵢ}(1−x_v),
* a clause OR(¬v for v∈T) for each transversal T, with polynomial x_T.

Every polynomial must vanish. Use GF(3), with x³ = x in the ambient
ring, Boolean equations x²−x, ordinary linear combinations, and products
of a derived row by a single variable. **At cap D,** input rows have
degree ≤ D and a multiplication premise must have degree < D. Degree
is measured after reduction by x³ = x. A refutation derives 1. Terms of
degree above the cap cannot be used as input even if they would cancel
later. Ignoring all such inputs in a search is equivalent to allowing a
proof to choose which equations it uses.

The least refutation degree, including the degrees of used inputs, is

    D* = max_{1 ≤ i ≤ g} (dᵢ + g − i).

In particular it is g+d−1 for equal group sizes d.

### Upper bound by contracting a group

Eliminate groups from smallest to largest. Inductively, for every T
choosing one variable from each group after i, we have all the rows
x_T x_v for v in Gᵢ. This holds initially by the negative inputs.
Multiply Qᵢ by the variables in T, one at a time. Put the group in order
v₁,…,v_d and write Pⱼ = ∏_{a≤j}(1−x_{v_a}). Start with x_T P_d. For
j descending from d to 1 add the derived row x_T x_{v_j} P_{j−1}.
That row is obtained from a child by repeatedly replacing R by
R − x_v R, each time using one product and one linear combination.
The sum is x_T P_{j−1}. We end with x_T. The largest degree in this
step is |T|+dᵢ = g−i+dᵢ and the last group gives 1. This constructs a
proof without closure search. [The checker](calculus.py) expands every
intermediate expression and checks every multiplication premise.

### Lower bound by keeping one variable absent in every group

Choose any index i. Fix one variable true and all others false in each
group before i. This sends its positive row to zero. Every negative row
becomes zero or a monomial meeting each of the h = g−i+1 remaining groups.
The remaining group sizes are all at least d = dᵢ. Restriction commutes
with linear combinations and products. Multiplication by a fixed variable
becomes zero or the identity. Restriction does not increase degree.

Define a linear normal form R by restricting to Boolean assignments
with at least one true variable in every remaining group. To represent
a function on this domain, first make every monomial squarefree. Replace
any factor x_G for an entire group G by the signed sum of its proper
subsets obtained by solving ∏_{v∈G}(1−x_v) = 0 for x_G. This strictly
lowers degree at every replacement. The resulting monomials miss at
least one variable in each group.

These monomials form a basis. For one group of size s there are 2^s−1
of them, as many as nonempty Boolean assignments. They span because
the usual point indicator polynomials span and the full product can be
removed. For several groups apply the same argument to products of point
indicators, counting the product of the dimensions. Thus R is unique,
degree nonincreasing, and R(x_v p) = R(x_v R(p)) since both sides give
the same function on the domain. In particular R(1) = 1.

Suppose D < d+h−1. A monomial of degree ≤ D meeting all h groups cannot
contain any entire group. We claim every derived row has normal form
supported only on monomials meeting all h groups. The Boolean and positive
rows give zero. The surviving negative inputs already meet all groups.
Linear combinations preserve the claim. For a multiplication premise of
degree < D, its normal form still has degree < D. Multiplication by a
variable and squarefree reduction keep each term meeting all groups
and of degree ≤ D. No entire group can occur, so the replacement rule
cannot drop a group. By uniqueness the claim holds for the product.
The empty monomial fails the invariant, excluding 1. This works for
every i and proves the stated maximum. The strict premise on products
matters here.

### Why a direct decision is much cheaper on this family

In the positive clause of group j resolve each variable v against the
negative clause for a fixed prefix followed by v. Derive these child
clauses recursively, ending at the original negative leaves. Only the
negations of the prefix remain. The empty prefix gives contradiction.
For equal widths there are d^g negative leaves, ∑_{j=0}^{g−1} d^j
positive leaves and d times that sum of resolution steps. When d=1
the latter sum is g. The generator uses this order and the existing
[separate stack checker](../grammar/verify.py) reads only the original
CNF, zero-based input indexes and signed pivots. It assumes no group
structure. On the example the proof has peak stack depth 5 and width 6.

If the formula omits any negative tuple, make precisely its variables
true. Every different tuple then includes a false variable. If a positive
clause is omitted, leave that group all false and choose one from every
other group. This proves minimality. In the full family the input itself
contains every tuple. Constructing a product of all assignments is
unnecessary. Checking coverage by counting requires distinct rows and
valid scopes. Duplicates can hide a missing row.

## Relation to the implementation that inspired this test

The public [quartic bridge](https://github.com/zizorobotics/pvsnp/blob/070b9714df4b44ade0f29bc90f80e4e588ff3e7d/experiments/quartic_bridge_SAT_full.py)
uses this rule in its **Boolean inequality** entry point. In the supplied
JSON each positive group has weights −1, right side −1. Each negative
transversal has weights +1, right side 3. All rows use ≤4 distinct
zero-based indexes. The sole violating tuple of each row gives precisely
the indicator polynomial above. At degree four there is also a short
proof of the obstruction. Map to the multilinear quotient x²=x. The
260 indicators have 260 different highest monomials of degree four.
Their span intersects degree at most three only at zero. The Boolean
rows map to zero. Every allowed multiplication premise must therefore
map to zero too. In particular no linear combination can produce 1.

The linked source explicitly reserves UNSAT for an unconditioned
constant refutation. Its SAT answer requires independent validation.
Thus on this input, assuming ordinary completion, the specified partial
protocol must return UNDECIDED. This is a deduction from the source and
the proof above. We executed our own checker only. The example concerns
that specific encoding. Other input reductions, including the project's
graph-coloring construction, require separate analysis.

For an extra rank check, there are C(20,4)−16·17 = 4,573 monomials of
degree ≤4 with exponents at most two and 2,517 squarefree ones. The
kernel of multilinearization has dimension 2,056, generated inside the
degree bound by Boolean equations times monomials. Indeed each repeated
factor can be eliminated by subtracting such a multiple. Adding the
260 independent images gives rank 2,316.

## Reproduce

From the repository root, using Python 3.12 without an external solver,

~~~sh
python3 -m research.quartic.check | diff -u research/quartic/tests.txt -
~~~

The test verifies all 4,160 local truth-table comparisons, enumerates all
65,536 assignments, checks a model for each of 260 single deletions and
replays the independent resolution proof. A sparse implementation of
graded Gaussian elimination queues every new leading row below the cap
for multiplication. Distinct leading monomials make the rows independent
and ensure all combinations of degree below the cap lie in the span of
the queued rows. Thus saturation decides precisely whether the allowed
closure contains 1. Each insertion enlarges a finite-dimensional space.
The ranks at caps 4, 5 and 6 are 2,316, 12,860 and 50,924 respectively.
At cap 7 it stops early upon finding the unit.

The checker also constructs both proofs for all 511 ordered positive
size profiles totaling at most nine variables, and verifies the threshold
by saturation immediately below and at it for all 66 nondecreasing profiles
totaling at most eight. These deliberately expensive experiments are
independent of any charged decision pass. To regenerate the three input
fixtures run `python3 -m research.quartic.instance`.
