# Search counts for the projection solver

These calculations refer to [the implemented search order](paths.py).
[examples.py](examples.py) generates the inputs. [check.py](check.py)
checks predicted events against both executables. The counts are scoped
to this algorithm and encoding.

## Realizing choices as roots

In `embed(k,g)` the first k clauses start with different positive variables
and continue with −a,−b. The next three have distinct fresh positive pivots
a,b,c with negative edges to the other two. Matching takes each first
literal. All later clauses over the original variables are roots. An
unselected negative edge reaches the permanent auxiliary cycle. A positive
exit at a root needs only its selected bit when contested. Thus on variables
appearing in both signs across roots, the root predicates are exactly the
original clauses of g over the selection bits.

## Moving a three-variable core

In `delayed(p)` there are p disjoint positive triples followed by the eight
signed clauses on u,v,w. Each triple's first two variables x have the link
(−u ∨ −v ∨ −x), the last has (−u ∨ −w ∨ −x). Every link is a separate root.
The full core is contradictory. Removing (−u ∨ −v ∨ w) forces u,v true
and w false, so every triple must use its last option. The links connect
the scopes into one component.

Before the core is touched, negative links can always follow −u. The first
unsatisfied triple gives three recursive continuations. Selecting option
one opens the first, forbidding it leads to the second choice, and forbidding
both forces the third. The still-free core keeps the maximum width at three.
There are three internal nodes per such triple decision. With all choices
made the solver selects u, then all scopes have width at most two. In each
u branch at least one remaining demand has two options, and no smaller
unsupported row intervenes. Binary solving then decides. Thus a failing
choice sequence costs three core nodes and a successful sequence two.
For the full core the recurrence is N(0)=3 and N(p)=3+3N(p−1). Removing
the indicated clause saves one node on the final sequence. Consequently

```text
nodes = (9·3^p − 3)/2 − [SAT].
```

When the core goes first and p > 0, a free triple prevents early binary
solving. On the complete core the first u choice gives two v choices in
each branch, each followed by a forced w and conflict. This gives 11 nodes.
With the missing clause, u and v are both selected. For each remaining
triple the first two selections fail immediately, then the third is forced.
The last triple switches to binary solving after the first failed selection.
Counting the initial u,v nodes gives 2 + 5(p−1) + 3 = 5p nodes.
At p = 6 the [observations](check.txt) are 3,279 versus 11 for UNSAT,
and 3,278 versus 30 for SAT, at identical lengths within each pair.

## Changing all positive row orders

`diamonds(b)`, b ≥ 2, encodes 3-coloring. Each vertex has a positive row
of three options. Each same-color exclusion (−x ∨ −y) is represented using
a fresh pivot z in (z ∨ −x ∨ −y) followed later by a root (−z ∨ −x ∨ −y).
The pivot is private and the root succeeds exactly when x or y is unselected.
The whole graph is connected. Each diamond is a four-clique missing edge
xy, so x,y receive the same color and its two other vertices receive the
remaining colors in either order. Chain b diamonds by identifying successive
endpoints. The extra closing edge forces different colors at the endpoints
of the chain, giving UNSAT. Without it the chain is satisfiable.

The initial matching shortcut is inconclusive. The exclusion graph has three
connected components, one per color, for 3b+1 rows. Its greedy clique
partition in each color consumes the first three vertices of each diamond
in numerical order, followed by a singleton. There is a matching to cliques
by assigning distinct colors within each such triple. The prefix defining
the pivots fixes this numerical order even when the later roots are shuffled.

For a positive row order on the closed chain let qᵢ be the number of proper
colorings induced on its first i vertices, q₀=1 and t=3b+1. At each proper
prefix of length i ≤ t−2 there are five child visits across the three
alternatives. The first two have select and forbid edges and the third is
forced. A conflicting selection fails immediately. An untouched row keeps
the maximum width at three. With one row left its first choice fails and
the forbid branch invokes the binary test, which also fails. Hence

```text
nodes = 1 + 5 Σ(i=0..t−2) qᵢ + 2 qₜ₋₁.
```

This remains true if the exclusion roots and literals are shuffled while
the positive row order is fixed. [orders.py](orders.py) enumerates induced
colorings and minimizes or maximizes the sum over prefix sets by subset
dynamic programming. The node extrema are 195 and 564 at b=2, and 459 and
3,987 at b=3. The executable checks use the optimizing orders and selected
other orders.

For every last vertex, qₜ₋₁ ≥ 3·2^b. Removing a chain endpoint leaves the
remaining endpoint color free and two choices in each diamond or end
triangle. Removing an internal shared endpoint makes two chains joined by
the closing edge, giving six ordered endpoint color pairs and two choices
per diamond or end triangle. Removing one of a diamond's other two vertices
leaves six unequal endpoint pairs, forces the remaining middle color and
leaves two choices in each other diamond. This explains the order-independent
growth for this search.

In natural order (q₃ⱼ₊₁,q₃ⱼ₊₂,q₃ⱼ₊₃) = (3,6,6)·2^j for 0 ≤ j < b.
Substitution gives 66·2^b−69 nodes. The open chain in natural order takes
9b+2 nodes. Its first accepted color sequence starts with color one and
repeats colors two, three, one. These use three, five and one child visits
per diamond.
