# Constructing a small proof by parsing the formula

**Result.** A deterministic linear-time recognizer and solver for a mixed
class of CNFs. It constructs either a model or a tree-like resolution
refutation directly from the input. In the unguarded class, a refutation
has at most 4m input leaves, at most 4m−1 resolution steps and proof stack
depth at most four, for m input clauses. The proof format is a stream of
input indexes and signed pivots. An independent checker verifies the
stream in linear time. Outside the class, [Python](solver.py) and
[C++17](solver.cpp) implement the same complete search.

There is also a [separate extended resolution compiler](ring.py) for a
family that makes the first solver examine exponentially many assignments.
It synthesizes acyclic definitions and a linear-size tree of constant-width
resolution steps. The theorem is about the specified family. Both parts
are written proofs and reproducible executable checks. A proof in Lean,
an instruction schedule within 2n+10 and a general linear decision bound
remain open. We make no priority claim.

## Why production order helps

A linear-length proof may still cost a great deal to find. A topological
sort checks the dependencies of already chosen definitions. It leaves
open which definitions to introduce, which clauses to combine, how many
candidate parses there are, and how to recognize satisfiable inputs.
Even a linear upper bound on extended resolution refutation length for
all unsatisfiable formulas would be substantial. Provided the certificates
are polynomial in *encoded* length and checkable in polynomial time, it
would place UNSAT in NP and imply NP = coNP. A polynomial-time decision
procedure is a further requirement for P = NP.

In this experiment an order comes from three computations with a bound
on total work. A spanning forest gives a projection. A queue records the
first cause of every forced literal. A strongly connected component (SCC)
gives the two needed paths. Reading the queue backwards lets one proof
step discharge a fact needed by arbitrarily many other steps.

### Which 3-3-CNF?

* With exactly three **distinct** names per clause and at most three
  occurrences per name overall, every input is SAT. Every set of s
  clauses has 3s incidences with at least s names. Hall's theorem gives
  different witness names for all clauses. Set each chosen literal true.
* Width at most three and total occurrences at most three have different
  behavior. Give every occurrence its own variable and link the copies of
  each old variable in a directed cycle of binary implications. The cycle
  forces equality. Copies belong to one original clause and at most two
  implications. This embeds arbitrary 3-CNF with linear growth in
  occurrences. See [occurrence_split](families.py) and Tovey,
  [A simplified NP-complete satisfiability problem](https://doi.org/10.1016/0166-218X(84)90081-7).
* Bounds per polarity also differ from a total occurrence bound. The
  embeddings and count arguments above should only be applied with their
  stated hypotheses. Repeated literals can hide short clauses.

## 1. Project opposite occurrence pairs

Use the [DIMACS parser](../../reference/dimacs.py) and its
[C++ counterpart](../../reference/dimacs.hpp), which intern only used
names in first-occurrence order. Normalize each clause by a timestamp
array of signed names, suppressing duplicates and discarding tautologies.

A name appearing in just one sign can satisfy every clause containing it.
Set it accordingly. A name appearing exactly once in each sign gives an
undirected edge between two clause vertices. Its truth value can satisfy
either endpoint. All other names are external. Parallel edges are allowed.
Find a spanning tree per component.

* If any vertex has a pure witness, root the spanning tree there. If the
  component has an extra edge, instead choose one endpoint as root and
  satisfy it by the extra edge. In both cases choose each tree edge to
  satisfy the child. Other edges are free. Remove the entire component.
* In a remaining tree on s vertices, the s−1 edges cannot satisfy all s
  clauses. At least one external literal in the component must hold.
  Conversely, root at that literal's clause and orient the tree as above.
  This proves exact projection to the union of the external literals,
  with a tautological union dropped. A tree with no external literal
  produces an empty clause.

For retained trees, all internal literals can also be eliminated by
resolution. Begin at the spanning-tree root and visit each next vertex
after its parent. The pivot is the unique edge joining this vertex to
the visited part. Its parent literal is still present. Resolving cancels
the pair and adds precisely the other literals. Non-tree edges are
absent. At the end, exactly the projected clause remains. Duplicates
collapse under ordinary set resolution.

## 2. Recognize a signed q-Horn projection

A q-Horn weighting here is a value w in {0, 1/2, 1} on each literal,
with w(−x) = 1−w(x) and total at most 1 on each clause. The basic q-Horn
class and its linear recognition have a history preceding this project.
See Boros, Crama, Hammer and Saks, *A complexity index for satisfiability
problems*, SIAM Journal on Computing 23(1), 45–60 (1994), and the
[other q-Horn line](../eliminate/README.md).

For distinct literals p and q in a projected clause, add formal arcs
p → −q and q → −p. These are **order constraints on weights**, separate
from any actual truth implications. Compress them with prefix nodes.
For the list x₁,…,xᵣ write hᵢ for a fresh node at each proper nonempty
prefix. Insert

* xᵢ → hᵢ and hᵢ₋₁ → hᵢ whenever their indicated prefix nodes exist,
* hᵢ₋₁ → −xᵢ whenever i > 1,
* and the contrapositive of every arc.

Each pair of different positions gives both required paths. Conversely,
a path segment with external endpoints and only auxiliary interior
vertices must run along a forward prefix or a contrapositive prefix in a
single clause. Its endpoints realize one of those pairwise arcs. Thus
SCC membership on the old literals is unchanged by compression.

Give each SCC a topological rank t. Assign 1 if t(x) > t(−x), 0 if
smaller, and 1/2 in case of equality. If x → −y then
t(x) ≤ t(−y) and t(y) ≤ t(−x). So w(x)=1 forces w(y)=0, and w(x)=1/2
forces w(y) ≤ 1/2. Every clause with a 1 now has just that one positive
weight. In every feasible weighting, x and −x in the same SCC force
w(x)=1/2 by monotonicity along paths. Hence a clause with three such
literals excludes a weighting. If there is no such clause, the displayed
assignment is feasible. This proves the recognition criterion.

For general input, walk the clauses in order and mark every additional
unmarked half-weight variable beyond the first two in each row as a
global guard. Later marks can only decrease the count of unmarked
half-weight variables in earlier rows. Assigning all b guards leaves a
q-Horn residual problem. The **unguarded** class is exactly b=0.

This class includes Horn and renamable Horn, as resolving opposite pairs
and deleting clauses preserve a fixed Horn orientation. It includes
2-CNF by width under the same projection and read-twice CNF by the
edge construction. It also includes incidence forests. Root each tree
at a clause and choose the polarity of each variable to be negative in
its parent clause. Every clause has at most one possible positive,
from its parent variable. Arbitrary bounded treewidth is a separate
condition, where bounded-size separator relations give another kind of
finite summary.

## 3. Force, find a cycle or construct a model

Omit satisfied projected clauses. The remaining pinned literals are all
false. A row consists of weight-zero antecedent literals and an output
that is empty, a weight-one head, or one or two half-weight literals.
A head starts false by default. Its complementary antecedent becomes
false if the head is forced true. Maintain a count of outstanding
antecedents per row. When it reaches zero:

1. An empty output conflicts.
2. A single head is forced. Record its first cause only, and update all
   rows containing its opposite once.
3. A binary or unary half-weight output becomes a true 2-SAT constraint.
   Add −x → y and −y → x for x OR y, with y=x for a unit.

A recorded force is necessary by induction on firing order. If no
conflict occurs, set all unforced heads false. Every inactive row is
satisfied. For the actual 2-SAT graph a conflicting pair x, −x in one
SCC gives paths in both directions, refuting either assignment.
Otherwise the larger-rank literal of each complementary pair satisfies
all implications by the same two rank inequalities. Extend to the
original through the tree orientations. This proves both decisions
and supplies an actual valuation.

## 4. Build the ordinary resolution tree

Write `i j` for pushing input clause j, counted from zero. Write `r x`
for replacing the top two clauses A, B by (A minus x) union (B minus −x).
The signed pivot x must occur in A and −x in B. All occurrences in
axioms are interpreted as sets. The [independent verifier](verify.py)
requires a single empty clause at the end and checks every pivot. It
also checks SAT valuations on the original, unprojected clauses.

Every projected row used below expands by the input fold from section 1.
**Keep falsified guards and antecedents as side literals.** A conflicting
empty output already gives a clause of such literals. Otherwise, follow
a simple implication path from p to −p. The first edge contributes −p
and its consequent, plus side literals. Each later row resolves away the
previous consequent. If an edge u → −u came from a unit, stop immediately
after processing it. Resolving with the unit consumes u and leaves no
−u to continue with. This matters even on a shortest path. For example,
the path from p through q and −q to −p uses (−p OR q), (−q), then the
first clause again. The first two rows already derive −p. An early
version tried to keep walking and was caught by the checker.

Consequently each path yields its initial negated literal with side
literals. Resolve the two conclusions once. Now read the queue of fired
heads backwards. If a head's complement occurs in the pending clause,
resolve it away with its recorded reason. That reason can add only
earlier antecedents and false guards. The same antecedent from many
reasons coalesces into one pending literal. Every pending antecedent has
a cause since all these rows were activated. Each cause is used at most
once. The result contains only false guards and is empty if b=0.

**Bounds.** Let m count source clauses, L all source occurrences and k
used names. Every binary row labels at most two arcs. A simple path uses
each arc at most once. The two paths together use any row at most four
times. Cause rows are disjoint from the binary rows and used at most once.
The same holds for the initial conflicting row when there is one. The
projection trees partition retained input clauses. Thus there are at most
4m input occurrences as proof leaves and at most 4m−1 internal steps.
The first completed path occupies one stack slot, the second running
path another, and the current tree fold at most two more. No derived
clause is referenced twice.

The checker uses a dense position array and a list of present literals
per live slot. Erase the pivot by swapping with the last entry. Scan only
the consumed right operand when merging, clearing its position entries.
Input literal visits are at most 4L. An input used on the right during a
tree fold pays only its own width. For each projected use, the total
width of these nonroot inputs plus the projected right operand could be
up to twice the component's volume. Across uses that bound is 8L.
The final join costs at most L more. Thus a conservative universal
bound is **13L** input and right-operand visits overall. The counter in the source measures
these visits and omits constant work per stack operation.

The linear result is for this compressed stream. Listing every literal
of every derived clause can be quadratic. On the perfect binary tree in
[the benchmark](bench.csv), each edge is an opposite pair. Breadth-first
folding grows the pending frontier by one per internal vertex, then
shrinks by one per leaf. There are 32,767 input clauses at height 15.
The solver emits 32,766 resolution steps. An expanded listing would
have 268,500,985 literal entries. Verification visits 131,062 input and
right-operand literals.

## 5. General search and scope of the time claim

Enumerate guards false first. Each failed leaf proves a clause of false
guard literals. If a clause omits the newest guard, it already refutes
the shorter prefix. Keep just that proof. Otherwise combine the two
children by resolving on this guard. All other literals are false under
the same shorter prefix. This induction finishes with a model or an
empty-clause derivation. At most 2^b complete trials occur. All graph
passes, queue updates, orientations and proof traversals terminate
because each visit has a finite index or marks a previously unvisited
item.

For the word-RAM asymptotic bound use the repository byte encoding,
dense indexes and ordinary charged word operations. Interning via the
decimal trie uses at most ten sibling comparisons per digit. The two
graph constructions have O(m+L+k) nodes and edges, including the prefix
nodes. Every source and projected row is scanned a bounded number of
times. Arrays are explicitly initialized. Traversals use iterative
stacks and queues. For b=0 the time and space are O(n) operations and
words including recognition, model lifting or certificate construction
and checking. An index or pivot takes one word and logarithmically many
bits. No exact leading constant of two has been derived.

Python's `solve(f, certificate=False)` enumerates every choice until a model
or exhaustion with O(n) working words and O(n·2^b) decision time. For
unbounded b the proof-producing modes can store an exponential output.
They retain up to b parent clauses and may repeatedly compact the proof
after cuts, giving conservative O((b+1)n·2^b) host-level work with
sufficient address width. This optional mode is intended for finite
diagnostics. Its largest outputs can exceed the linear address space
of the target RAM. C++ saturates the diagnostic trial count at SIZE_MAX.
Python's exact trial count can require b+1 bits. Amortize binary increment
by bit changes in a word-array counter or omit it for the RAM decision
bound. The host timing of either language is separate. Both kernels
use the same discovery order, arc order, queue and false-first sequence.
Their per-step invariants imply identical returned witnesses up to host
resources. The test harness compares the entire output stream.

## Experiments

From the repository root, use Python 3.10+ and g++ with C++17.

~~~sh
python3 -m research.grammar.check | diff -u research/grammar/check.txt -
python3 -m research.grammar.check --quick --sanitize | diff -u research/grammar/sanitize.txt -
python3 -m research.grammar.bench | diff -u research/grammar/bench.csv -
python3 -m research.grammar.check_ring | diff -u research/grammar/ring.txt -
printf 'p cnf 1 2\n1 0 -1 0\n' | python3 -m research.grammar.solver
g++ -std=c++17 -O3 research/grammar/solver.cpp -o /tmp/grammar
printf 'p cnf 1 2\n1 0 -1 0\n' | /tmp/grammar
~~~

[The full run](check.txt) covers all 0–3 ordered clauses of width 0–2
on two names including duplicates, every subset of the 16 signed
full-width clauses on four names, 5,000 seeded random formulas and
27 controls. Independent enumeration checks all but the analytically
specified controls. All 80,287 results passed, with 5,021 UNSAT proof
streams verified. [The quick suite](sanitize.txt) uses ASan and UBSan.
Python reports a model or postfix commands on successive lines. C++
prints one line containing the decision, projected count, guard count,
trials and either the model or compact commands such as `i0 i1 r1`.

A [mixed example](families.py) combines unit prerequisites and a cycle
of equivalences. An edge clause (x OR y OR −h) is expanded to
(x OR a OR b), (−a OR y OR −h), (−b OR y OR −h) with fresh a,b. It
projects back to the intended clause. Two extra trees for p and −p each
have rows (x OR a OR b), (−a OR −x), (−b OR −x). Their projections are
tautologies. Before projection the weighting demands w(a), w(b) ≥
1−w(x) and w(x)+w(a)+w(b) ≤ 1, hence w(x)=1. The opposite demands
conflict. The original is therefore outside q-Horn. Even the active
contradictory cycle alone forces all its wire literals to half weight
by mutual paths in the weight graph after each expanded edge is
restricted to its x,y,a,b positions. Each row (x OR a OR b) would
then have three halves. At parameter 10,000 both outcomes finish
in one trial. The UNSAT proof uses 69,999 resolution steps at depth four.

See [the ER experiment](ER.md) for an explicit way to compress the
exponential parity branch family. These tests concern the named
programs and leave the general SAT budget open.
