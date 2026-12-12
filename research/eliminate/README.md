# Lazy elimination with signed guard preferences

[Python](solver.py) and [C++17](solver.cpp) decide general CNF. The main
guarantee is **one search node whenever the minimal guard conflicts admit a
q-Horn weighting**. This includes q-Horn inputs and cases in which eliminating
the interior removes the difficult clauses. The weighting is only used in
the proof. Neither solver enumerates the projected clauses.

These are written proofs and finite executable checks. The stated bounds
are asymptotic. A Lean verification and a general 2n+10 instruction bound
remain open.

## Reproduce

From the repository root, use the [shared DIMACS profile](../../MODEL.md).

```sh
c++ -std=c++17 -O2 research/eliminate/solver.cpp -o /tmp/eliminate
printf 'p cnf 1 2\n1 0 -1 0\n' | /tmp/eliminate --stats
printf 'p cnf 1 1\n1 0\n' | python3 -m research.eliminate.solver --stats
python3 -m research.eliminate.check
python3 -m research.eliminate.check --sanitize
```

Both programs accept `--no-matching` to use only a binary interior and
`--replay` to regenerate all exchange transcripts. Without `--stats` they
print just SAT or UNSAT. The diagnostic C++ event counters saturate at
2^64−1. Decisions use neither these counters nor arbitrary-width input names
as array indices.

## What a partial assignment tests

Remove tautological clauses and duplicate literals. Partition variables into
guards X and interior Y. For a consistent set P of true guard literals, keep
only clauses whose guard literals are **all already false**. Test the remaining
interior clauses for satisfiability. Write F(P) for this result. An active
empty clause fails. Adding pins can only activate more clauses, so failure
persists. F is necessary for extending P to a model, and sufficient when P
assigns every guard.

Two linear-size constructions compete for the larger interior.

* Greedily insert a variable into Y if no affected clause would then have
  more than two interior literals. For each active binary row (a ∨ b) use
  the implications ¬a → b and ¬b → a. Units have a single implication.
  A variable in the same strongly connected component as its negation
  gives a contradiction. Otherwise assign the later component in a
  topological ordering true for each complementary pair. Contraposition
  ensures every edge preserves truth.
* Start with variables having at most one positive occurrence. Keep only
  clique components of the graph of unconditional negative binary clauses
  on those variables, ignoring duplicate edges. For every other row with
  multiple interior literals and a negative one, move its interior variables
  to X. Deletions preserve the surviving cliques and can only shorten rows.
  Active interior clauses now give disjoint positive demands, unary bans or
  unconditional exclusions within a clique. Match each demand to one
  distinct clique containing an unbanned option. A model gives this matching
  by choosing one true literal per demand. A matching gives a model by
  turning on just its chosen options. An augmenting search from the new
  demand is sufficient at each prefix since the previous prefix is fully
  matched. Failure leaves no larger matching by the alternating-path
  characterization.

## A search node

The path fixes some guards. Every call to F below includes the path. Each
free guard starts in its own signed block. At any stage an oriented block
selects a default literal on each member. Block zero is neutral. **Block
membership changes only preferences. It never constrains a model.**

1. Start with no forced literals. If F fails on the forced literals, reject
   this node. If adding one default fails, force its opposite. Repeat until
   stable. Every forced value holds in all extensions by monotonicity.
2. On neutral guards, insert the implication p → q whenever F fails on
   the forced literals plus p and ¬q. Include the unary case q = ¬p.
   Generate neighbors on demand in both passes of the component algorithm,
   using contraposition for reverse edges. Contradiction rejects the node.
   Otherwise take the resulting binary model.
3. Combine forced values, surviving defaults and the neutral model. A
   successful F now certifies SAT. On failure, delete pins in reverse order
   whenever failure persists. The result B is inclusion-minimal since any
   successful deletion test stays successful as other pins are removed.
4. If B has no surviving default, it contains at least three neutral pins.
   With at most two, the forced-set check or the neutral implications would
   have prevented failure. Split on one such neutral variable, visiting
   both values unless a model is found. Otherwise take two default block
   labels a,b from B. If only one is available, B also contains a neutral
   pin by the final single-default test. In this case take b = a. Exchange
   preferences as below and try again.

### Why the exchanges terminate

With h nonneutral blocks keep a list H of their preferred signed labels.
Imagine the permutation H followed by the negated reverse of H. An exchange
replaces a,b in H by −b,−a, recording arcs a → −b and b → −a. In the
permutation it swaps those two pairs of positions, once for a = b. Each
source precedes its target just before its swap.

If all arcs recorded so far form an acyclic graph, take a topological order
of that final graph. Each swap strictly **increases** the inversion count
relative to this order. The exchanged pair becomes inverted and intermediate
entries cannot cause a net loss. There are at most (2h)(2h−1)/2 inversions.
Thus 2h² exchanges require a cycle. The code removes sources repeatedly,
then follows predecessors to exhibit one. It can replay a deterministic
transcript from its starting H, storing only a linear prefix for early checks.

Identify labels on the cycle, and their negatives correspondingly. If it
contains a complementary pair, send all participating blocks to zero.
Otherwise the cycle contains at least two distinct blocks because opposite
labels cannot both be in H. Either way h decreases. With h = 0 the trial
decides or splits. Consequently each node terminates, and every split pins
one more guard. Depth-first traversal is exhaustive by steps 1–4.

### A sufficient condition for zero splits

At the root give every signed guard pin p a weight w(p) in [0,1] with
w(p) + w(−p) = 1. Suppose the sum on every inclusion-minimal failing set B
is at most one. Inductively equal block labels have equal weights, negation
complements them, and neutral pins have weight 1/2. For two defaults in B,
w(a) + w(b) ≤ 1. For a single default and a neutral pin, w(a) ≤ 1/2.
Thus every recorded arc is nondecreasing in weight, including the repeated
case. All labels on a cycle have equal weight. A complementary pair forces
weight 1/2, proving the invariant after a merge. Three neutral pins in B
would sum to at least 3/2, so the solver decides at the root.

For q-Horn input assign complementary literal weights summing to one,
with every normalized clause of weight at most one. Set w(p) equal to the
input weight of ¬p. Given minimal B, the active interior clauses alone are
unsatisfiable. Resolve away interior variables, retaining guard literals in
each derivation. This gives a clause containing only guard literals false
under B. Indeed eliminating y by all non-tautological resolvents is exact
because incompatible requirements on y are exactly the falsified resolvents.
No guard tautology is possible in these active clauses. A resolvent has
weight at most 1 + 1 − 1 = 1, since its pivot literals were complementary.
The surviving guard literals must include every pin of B negated. Otherwise
the same derivation witnesses failure with fewer pins. This proves the
required weight condition without constructing the resolution closure.

## Costs and evidence

Let n count input bytes, k used names, g guards and D the maximum split depth.
The parser uses a digit trie. Normalization, guard selection, active rows,
component traversals, matching data, search path and transcript buffer use
O(n) words in total, or O(n log(n+2)) bits. Clique checking counts directed
adjacencies once and tests the quotient and remainder by component size,
which can be charged O(log(n+2)) word operations per division. Preprocessing
therefore fits O(n log(n+2)) operations. A query costs Q = O(n) with binary
rows or O(n(k+1)) for matching. A trial uses O((g+1)²) queries, including
repeated propagation and streamed adjacency scans. At most g merges,
O((g+1)²) exchanges per stage and O(g+1) replay passes per stage give a
conservative O((g+1)^6 Q) per node. Early cycle checks scan geometrically
growing prefixes and fit this bound. The path has D ≤ max(0,g−2) and at
most 2^(D+1)−1 nodes. These are algorithmic upper bounds with ordinary
indexed arrays. Event counts omit work inside each event.

[The checker](check.py) compares decisions to independent direct assignment
enumeration and compares all Python and C++ counters. It also evaluates raw
clauses under all partial guard assignments on selected domains. The
[recorded output](check.txt) used Python 3.12.14 and GCC 14.2.0. The
sanitized run gave the same output. All 512 seeded weighted cases used one
node. Complete ternary truth-table exclusions exercise splits on both
outcomes, and the replay tests exercise cycle recovery without stored arcs.
The remaining question is how to handle large unweighted guard conflicts
without repeated trials or deep search.
