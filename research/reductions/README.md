# Project SAT onto unmatched clauses

[Python](paths.py) and [C++17](paths.hpp) decide unrestricted CNF with a
matching, directed walks and a search over shared terminal choices. The
projection can solve some large inputs by a second matching or a binary
implication graph. The proof below gives linear working storage and a
parameterized time bound. [Two families](families.md) quantify the cost
of the remaining search for this implementation. These are written proofs
and finite checks. Lean verification and the 2n+10 general bound remain open.

## Reproduce

Use the [shared byte encoding](../../MODEL.md) from the repository root.

```sh
c++ -I. -std=c++17 -O2 research/reductions/paths.cpp -o /tmp/paths
printf 'p cnf 2 2\n1 -2 0 2 0\n' | python3 -m research.reductions.paths --stats
printf 'p cnf 1 2\n1 0 -1 0\n' | /tmp/paths --stats
python3 -m research.reductions.check /tmp/paths --quick
python3 -m research.reductions.check /tmp/paths
```

[check.txt](check.txt) records the full run using Python 3.12.14 and GCC
14.2.0. The [checker](check.py) compared decisions and counters on 318,969
instances. It uses direct truth tables for general small cases, a choice
enumerator for disjoint rows and analytic expectations for structured inputs.
It also audits partial queries by enumerating negative support sets and the
DAG filter by enumerating paths. The quick suite passed with
`-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie`
in place of `-O2`. Statistics count events such as visited literals.
Each event can require multiple instructions.

## Projection theorem

Find a maximum matching between clauses and the variables they mention.
When adding a clause to an optimally matched prefix, any increase requires
an augmenting path starting there, so one breadth-first search suffices.
Flip each matched variable if necessary to make its matched occurrence
positive. Call the matched clause of x its owner. Call unmatched clauses
roots. The all-true assignment covers every owner.

In the directed graph a negative occurrence −x leads to the owner of x.
A positive occurrence x can terminate a walk. Any variable occurring in a
clause reachable from a root is matched. Otherwise the path to that clause
followed by the edge to the unmatched variable augments the matching.
Choose a shortest path so its clauses and traversed negative variables are
distinct. None of its negative edges is a matched edge because the matched
occurrence is positive and returning to the same owner would repeat a
clause. Unreachable owners already have their positive pivot.

A **witness** for a root is a path following negative edges, ending either
by closing a cycle or by taking a positive exit x absent among the path's
negative variables. A positive pivot of the current owner is therefore
unusable. Mark x as contested if two distinct roots can respectively
traverse −x and see an off-pivot positive x, even allowing unusable exits.
This conservative marking is computed before restricting any edges.

For a set S of selected contested variables, forbid negative edges to S.
Permit positive exits only when uncontested or in S. Then

> The formula is satisfiable exactly when some S gives every root a witness.

A model supplies a true literal in the root. A negative choice −x makes
the pivot of its owner false, so continue with another true literal there.
Finiteness yields a cycle or a compatible positive terminal. Take S to
contain the contested terminals used. Conversely, take one witness per
root. Set all traversed negative variables false and all others true. No
terminal can conflict within its own path, and a conflict across paths
would have made the variable contested, where selection forbids it. Each
root and each owner of a false pivot has its next witness literal true.
All other owners have a true pivot.

Thus a solution needs at most one selected variable per root. Initial
reachable contested scopes give independent components by unioning roots
with overlapping scopes. Restrictions can only shrink reachability. Each
component can discard all its pins after solving.

## Exact queries and search

An unpinned contested variable is provisionally unselected. A negative pin
keeps it unselected and a positive pin selects it. A depth-first walk detects
reachable cycles. In an acyclic walk a positive x in clause u is usable
exactly when the owner of x does not dominate u, meaning some path reaches
u without visiting that owner. If that owner is unreachable the condition
holds automatically.

Process the reachable DAG in topological order. The strict dominators of
a nonroot vertex are the intersection of its predecessors' dominator sets.
These sets are ancestor chains, so the parent is the lowest common ancestor
of the predecessors. The extra jump pointer is an ancestor at a depth
determined solely by the current depth, by induction on the parent and its
two jumps. Equal-depth nodes with different jump targets can jump together
without skipping their common ancestor. With equal targets they take one
parent step. Leveling the deeper node never passes the requested depth.
This proves the exit filter even using the conservative bound of one step
per tree level.

An unsupported root has a list of available exits among the unpinned
contested variables. Any successful extension must select one of these.
Deleting more negative edges cannot create a cycle or a new path. Each
listed exit works individually because its path already avoids its owner.
Choose the shortest such list. An empty list rejects the node and a
singleton forces its entry. Otherwise try selecting the first entry, then
forbidding it. Recheck all roots because selecting a terminal may destroy
a different witness. Stop positively when all roots have witnesses. An
unsupported node already using as many selections as roots can be dropped
when searching for a solution of the bounded size proved above.

Two shortcuts preserve completeness.

* With at most two free variables in each residual scope, enumerate its at
  most four selections and forbid each failing tuple by a clause. This
  exact conjunction is 2-CNF. A complementary pair in one strongly connected
  component is contradictory. Otherwise assigning the later component of
  each complementary pair true in topological order satisfies every
  implication by contraposition.
* Before branching, test whether the component is a conjunction of disjoint
  positive choice rows and pairwise exclusions. Recognize an exclusion by
  its entire binary table. For a positive row, each option must retain a
  path even with the entire scope selected. These paths survive any smaller
  selection containing their respective terminals. The earlier necessity
  argument proves exact equivalence. Ignore options outside the rows by
  leaving them unselected. In the exclusion graph, a matching from rows to
  distinct connected components suffices for SAT. Conversely any model
  matches rows to distinct cliques in every clique partition. Failure on
  the computed greedy partition therefore proves UNSAT. When the graph is
  a disjoint union of cliques this test decides both outcomes. Inconclusive
  cases use the exact search.

## Costs

Let n count file bytes, k used variables and m clauses. Each is O(n).
The parser uses a digit trie. The matching, root lists, walk stacks,
dominator arrays, grouping data, exclusion edges, binary graph and trail
fit O(n) words, or O(n log(n+2)) bits. Positive row options are stored
only when disjoint. Root scopes are regenerated as needed. At most four
binary table entries per root are stored.

For component j with c contested variables and r roots, the number of
visited search nodes is at most

```text
B(c,r) = sum over d = 0..c of sum over i = 0..min(d,r) of binomial(d,i).
```

A path of length d fixes distinct variables and is determined by its select
or forbid choices. At most r choices select a variable. The all-branch
bound is 2^(c+1)−1. For fixed r the displayed sum is polynomial in c.
One query costs O(n(k+1)) with the conservative tree climb bound.
Each search node uses O(r) queries, even for the binary shortcut.
The initial matching, grouping, per-component sorting, recognition and
additional matchings fit O(n³) total by charging O(n²) per component and
O(n(k+1)) per initial root query. Thus a conservative overall decision
bound is O(n³ + n(k+1) Σⱼ rⱼ B(cⱼ,rⱼ)) word operations, excluding optional
diagnostics. The next opportunity is to exploit structure of the residual
exclusion graph beyond clique partitions.
