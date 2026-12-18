# Shared parameters and parity at cut vertices

[Algorithm](projection.py) · [small checks](projection.txt) ·
[composition checks](across.txt) · [degree-four construction](reduction.py) ·
[charged ring program](README.md)

This note gives a constructive criterion for a class of Boolean constraint
networks. It separates three resources that can differ greatly. They are
the number of local edge bits, the number of graph blocks meeting at one
constraint, and the number of shared-parameter guards on one local tuple.
[Lean](Ring.lean) checks the local square, two-child and checksum
identities. The remaining results are written proofs and executable
experiments. No priority
claim or general polynomial SAT algorithm is implied.

## Language

Let G be a connected loopless multigraph with at least two vertices.
Each edge carries one bit. Each vertex v forbids a subset F_v of the
binary tuples on its incident edges. The tuple order is the order of
those edges in the input. We require **no two forbidden tuples at a
vertex to differ in exactly one position**. We call this independence in
the Boolean cube. It allows a partial choice of all but one incident bit
to be completed at that vertex. It places no bound on vertex degree.
For example a ternary constraint may forbid just 000 and 111.

Each row is one ordinary clause, falsified precisely by that tuple.
We also allow a guard on a row, a conjunction of signed literals of
external parameter variables. The corresponding clause has the negation
of each guard literal appended to it. The row is forbidden when the guard
is true. A guard fixes distinct parameters consistently. Empty guards
are true. Parameters may recur at any number of vertices. At one vertex,
guards of the same row must be pairwise disjoint. Guards of adjacent
rows must be pairwise incompatible, ensuring independence for every
parameter assignment. These conditions can be checked by comparing pairs
of guards. The graph and partition are supplied for this analysis.
Discovering a partition in raw CNF has an additional cost.

The [ring example](README.md) is the one-block case with two incident
wires at each vertex. For a fixed pair of wire values, the guards for
a failed product comparison can overlap. A disjoint version partitions
the event Y_p Y_q = 0 into Y_p = 0 and Y_p = 1, Y_q = 0. The charged
ring recognizer reads the original three clauses directly.

## A necessary and sufficient obstruction at fixed parameters

Take the edge blocks of G, including each bridge as its own block. Two
parallel edges may form a block. Consider the bipartite tree with one
node for each original vertex and one for each block, with incidence as
adjacency. This is the usual block-cut tree with non-cut vertices kept
as leaves. For an edge assignment x let q(v,B) be the XOR of the bits
on the edges of B incident to v.

**Theorem.** The edge constraints are unsatisfiable if and only if
there is a bit p(v,B) on each incidence satisfying both requirements.

1. At each v, every tuple whose parities on its incident blocks agree
   with the prescribed p(v,B) is forbidden at v.
2. In each block B, the XOR of p(v,B) over its vertices is
   (|V(B)|−1) mod 2.

**Sufficiency.** A satisfying tuple at a vertex has to disagree with
at least one label. The XOR of actual parities q(v,B) in a block is
zero because each edge is counted twice. If all the block's labels
disagreed, the prescribed XOR would be |V(B)| mod 2. Hence B accounts
for at most |V(B)|−1 disagreements. Summing over blocks gives |V(G)|−1,
by the tree identity, too few to cover all vertices.

**Necessity.** Suppose there is no satisfying assignment. Root a spanning
tree at r and fix arbitrary bits on nontree edges. Work from the leaves
to r. At each nonroot vertex the parent edge can satisfy the local
constraint by independence. Now just r violates its constraint. Flipping
any edge from a uniquely violated vertex repairs it. Only the other
endpoint can now violate a constraint, and must do so under the
unsatisfiability assumption. Thus flipping successive edges along any
walk moves the unique violation to the endpoint.

For each vertex v start from the same initial assignment and move the
violation from r to v along a simple path. Let p(v,B) be the resulting
parity at v for B. At r nothing changes. For every other v only the
incidence with its parent block in the rooted incidence tree is toggled
at the endpoint. Indeed its final edge belongs to that block. For each
B exactly |V(B)|−1 endpoints have B as parent, giving the required XOR
relative to the initially even parities.

Starting with the violation at v, flip any pair of distinct incident
edges from one block B by going out along one, following a path avoiding
v inside B and returning along the other. Such a path exists by the
block property. It may have length zero for parallel edges. A bridge
offers no pair. This closed walk returns the violation to v and toggles
precisely the selected two local bits. Pair toggles generate every
even change within each group. All tuples with the chosen parity vector
are therefore forbidden, completing the proof.

## Linear projection on explicit tables

For a vertex of degree d meeting b blocks, one parity vector describes
a fiber of exactly 2^(d−b) local tuples. The vectors whose entire fibers
are forbidden form an independent set in b dimensions. Two neighboring
vectors would have adjacent tuples, by flipping one edge of the changed
block. Root the incidence tree at any vertex and process it bottom-up.

* A block sends its required parent bit by the XOR equation of the theorem.
* At a nonroot vertex, the child labels are known. Count matching rows
  separately for the two possible parent parities. At most one count can
  reach 2^(d−b). Send its bit if it does. If neither does, no certificate
  exists, so return SAT.
* At the root only the count for its prescribed child labels matters.
  Equality to the fiber size proves UNSAT. Otherwise return SAT.

This algorithm is [fixed](projection.py). One traversal of an explicit
row suffices to compute its group parities, compare and count. No list
of all possible parity vectors is required. When d−b is too large for
the word, the row count cannot reach the threshold. Saturating a doubled
counter above the number of rows also suffices. The edge-stack DFS takes
linear time and storage. With dense edge indices, one bit entry per local
position and distinct rows, total work and space on a conventional word
RAM are linear in vertices, incidences and total explicit row entries.

Even checking the input independence condition can be done within this
asymptotic bound. Build a binary prefix trie and a reversed suffix trie
per vertex. Reject duplicate rows at terminals. For each row and each
position record the node IDs of the strict prefix and strict suffix and
the omitted bit. Sort by the two IDs with two stable counting passes.
The ID ranges and number of records are bounded by the number of row
entries. Opposite omitted bits at equal keys identify exactly a neighboring
pair. The reference Python validation instead tries every one-bit neighbor
in a set of integers. Its runtime includes hashing and the actual precision
of shifts. This asymptotic implementation argument does not assign a
2n+10 ledger to Python or to input partition discovery.

## One block with arbitrarily reused parameters

For one block each vertex can forbid at most half its incident tuples.
For every parameter assignment to give UNSAT, every vertex must forbid
exactly half, by the theorem. The converse local characterization follows
by counting edges of the Boolean cube. An independent set of half the
vertices has every cube edge crossing to the complement. The cube is
connected, so that set is a full parity class. This includes d = 1.

With disjoint guards on each row, the average number of forbidden tuples
at a vertex is the sum of 2^(−guard width) over its records. Equality
to 2^(d−1) is equivalent to reaching that maximum for every parameter
assignment. Use a common power-of-two denominator. The arithmetic needs
only O(d + maximum guard width + log(number of records + 2)) bits.
Any deficient vertex proves SAT for some parameter valuation.

When all counts are full, the required satisfying parity at a vertex
is one exactly when its all-zero row is forbidden. The latter indicator
is the XOR of the corresponding disjoint guards. Thus unsatisfiability
for every parameter valuation is equivalent to the XOR of all zero-row
guards being identically one. This is [guarded](projection.py).

### Deterministic identity test without expanding negative literals

For m guards append a constant true coordinate. Start with an all-ones
vector of m+1 bits. Setting a parameter to either Boolean value zeros
exactly the coordinates of guards it contradicts. The two possible
coordinate masks are linear maps over the binary field. Maintain a basis
for the span of the vectors reachable after each prefix. Apply each
mask to every current basis vector and extract a basis of the union.
Linearity proves the invariant by induction. At the end the XOR plus
one vanishes on all assignments exactly when the parity functional
vanishes on the whole span, equivalently on every basis vector.

The routine [constant_one](projection.py) takes at most O(k(m+1)³)
bit operations for the eliminations on k parameters, plus construction
of the masks. Working storage is O((m+1)² + k(m+1)) bits beyond the
input indexing. Negated guard literals need no algebraic expansion.
This is a span test for a layered linear representation. Real-valued
transforms or a modular test on the number of solutions are unnecessary.

## Composing across cut vertices

[Across](projection.py) extends the method to arbitrarily many blocks.
The complexity depends on the number of blocks meeting at each vertex.
Even a vertex incident to many edges may belong to one or two blocks.

**Theorem.** With arbitrary external parameter sharing and the stated
guard conditions, satisfiability is decidable in deterministic polynomial
time if each vertex meets at most two blocks. This extends to three
blocks if the maximum number M of guards per individual tuple is bounded
by a constant. With three blocks and unrestricted M the algorithm has
a quasipolynomial upper bound.

**Symbolic messages.** Represent a bit function as an XOR of signed
cube indicators. Addition concatenates terms with cancellation. Multiply
two indicators by taking the union of their pins, deleting conflicts.
A product of sums is distributed explicitly. Process the incidence tree
as before. An early failure of a prescribed fiber for even one parameter
valuation proves SAT. Provided no such failure has occurred, the child
labels are uniquely determined for all valuations. At a block, XOR
those labels with the block constant to get the parent label.

At each vertex designate one edge in each incident block. An incidence
vector has a representative tuple supported on just those designated
edges. Representatives of adjacent vectors differ by one bit. Membership
of a representative in the forbidden rows is a function given by at most
M cube indicators. A full forbidden fiber implies that its representative
is forbidden. We first predict the required label, then verify the entire
fiber. This order permits arbitrary predictions where no valid label exists.

* With no child block, predict the indicator of the representative for
  parent parity one. An actual full fiber for zero excludes that representative.
* With one child bit h and parent bit z, take the OR of the indicators
  for the two off-diagonal representatives (h,z) = (0,1),(1,0). Call
  it A. A full diagonal fiber excludes both of those representatives,
  as each is adjacent to its representative. A full off-diagonal fiber
  includes one of them. Thus the required prediction is z = h XOR A.
  Compute the OR as a+b+ab over the binary field.
* With two children order them by subtree size, the larger h and the
  smaller s. Compute A_0 and A_1 by the preceding square argument with
  the smaller coordinate fixed respectively at zero and one. Predict

      z = h + A_0 + s (A_0 + A_1).

  Only the smaller subtree polynomial is multiplied by local data.

To verify predictions, a vertex with fewer than 2^(d−b) distinct listed
rows already proves SAT. Otherwise 2^d is at most 8 times the listed
row count since b ≤ 3. Enumerate its tuples, including absent rows.
For each tuple multiply the indicators for agreement with each predicted
parity by one plus the forbidden indicator of the tuple. Test whether
this product is identically zero by the preceding basis algorithm. If
any product is nonzero, the tuple certifies a failed prediction at some
parameter assignment. At that assignment any possible full fiber would
have had the predicted label by the representative argument. Hence there
is no obstruction and the formula is SAT. At the root simply check all
child labels, with no prediction. If all tests pass, the obstruction
theorem proves UNSAT at every valuation. These checks justify each
bottom-up step, including predictions in the presence of multiple
possible external valuations.

**Size.** Let L include graph size, local tuple bits, guards and their
parameter names. Each offset A has at most H = 2M+M² terms. At block
nodes operand lengths add. At a vertex with one child the increase is
at most H. At a vertex with two children at most H local terms are added
and the smaller subtree's length is multiplied by at most 2H. Every
root path enters a smaller subtree at most log₂(2L) times, since its
node count at least halves at each such step. Thus polynomial lengths
are bounded by O(L(1+H) max(1,2H)^(log₂(2L))). If b ≤ 2 no such
multiplication occurs. Each term stores at most one pin per parameter.
Verification multiplies at most four sums and does a polynomial-size
span calculation in the resulting term count. This proves the stated
bounds, including 2^O(log² L) for unrestricted M at b ≤ 3. This
analysis gives no linear-space bound for symbolic messages.

## Four blocks already encode general 3-CNF

[The reduction](reduction.py) produces a tree of maximum degree four
with at most one guard per row. Leaves transmit values of signed input
literals to their parent. They forbid edge value zero when the literal
is true, and one when it is false. The two guards are incompatible.

For a binary operation f, create a node receiving subtree outputs a,b
and a third input t computed by a separate XOR node on fresh copies of
the same two subtrees. The parameter names are shared across copies.
The XOR node forbids its four wrong parity tuples, which are independent.
The four-edge node forbids exactly the tuples

    (output, a, b, t) = (1+f(a,b), a, b, a+b).

Different pairs (a,b) give triples (a,b,a+b) differing in two positions,
so independence holds for every f. Induction shows that for fixed
parameters every subtree forces its correct output, and assigning those
outputs satisfies every internal constraint. A final degree-one node
requires true. The entire tree is satisfiable exactly when the input is.

Use two OR gates per three-literal clause and a balanced tree of AND
gates over clauses. There are two copies of each argument at each
internal gate. For m clauses the constant-size leaf constructions
therefore expand to O(m²) vertices by the balanced recurrence. Sparse
names and explicit CNF translation take polynomial encoding length.
The guarded problem is in NP by evaluating an assignment. It is thus
NP-complete already for these degree-four trees. This distinguishes
the role of unrestricted reuse of the parameters. For fixed parameter
values the tree still has the linear projection proved above.

A useful next target is to remove the products of symbolic messages at
four incident blocks. For arbitrary guards the reduction shows exactly
which general SAT instances such a procedure would also solve.

## Checks

~~~sh
python3 -m research.nonlinear.check_projection | diff -u research/nonlinear/projection.txt -
python3 -m research.nonlinear.check_across | diff -u research/nonlinear/across.txt -
~~~

The first suite includes all independent local tables on representatives
of the connected simple graphs on two through four vertices, plus parallel
edges and parallel blocks sharing a cut vertex. It also exhausts pairs of
slices on one external parameter for three one-block graphs, checks cube
identities and tests a partition on 300 bits. There are 1,732,096 small
records and two decisions on a path with 100,000 vertices. The second
suite compares 1,800 seeded guarded instances to independent exhaustive
assignments and checks the reduction at all eight valuations on 316
three-variable CNFs. The displayed bounds are proved separately.
