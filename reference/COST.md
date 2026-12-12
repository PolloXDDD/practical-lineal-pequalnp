# Correctness and tight cost of the reference search

**Scope.** This is a written analysis of [Python](prefix.py),
[C++](prefix.hpp) and [one scalar implementation](ram/prefix.ram).
The recursive CNF search, its basic event bounds and the `full` examples
are [proved in Lean](../formal/README.md). The parsing and implementation
arguments and the tight byte-length analysis below are separate mathematical
arguments. These bounds apply to this search order and scan rule only.

Use $n$ for the complete number of [input bytes](../MODEL.md),
$k$ for distinct variables used, $m$ for clauses, $\ell$ for literal
occurrences and $r=\ell-k$ for the number of occurrences after a name's
first. Denote the search counters by $N,C,L,F$ in output order.

## From bytes to a dense formula

[dimacs.py](dimacs.py) and [dimacs.hpp](dimacs.hpp) reject bytes above 127
even inside comments. Splitting at LF and separating on the five other
specified whitespace characters produces the same token sequences. A
line is skipped exactly when empty after splitting or its first token
starts with `c`. Both require exactly four fields on the first remaining
line, including the literal `p cnf` fields. Removing leading zeroes with
a single zero retained gives canonical decimal header fields.

After the header, the exact token `0` commits the accumulated clause,
including an empty one. Every other token must have at most one leading
minus and a nonempty decimal magnitude starting in 1–9. Ordering digit
strings by length and then lexicographically gives numeric ordering on
these magnitudes and the canonical bound. Neither implementation converts
a potentially unbounded identifier to a host integer. The final clause
must have no uncommitted literals. Comparing the decimal representation
of the actual clause count to the canonical declared count enforces
equality without converting the declared count.

Each trie vertex represents the digit string on its path from the root.
Inserting an absent child creates exactly that path extension. Each
vertex has at most one child per digit, so scanning a sibling chain takes
at most ten comparisons. The terminal field is filled once on the first
complete occurrence of its name. Prefixes of longer names therefore
remain distinct. Python holds node references and C++ stores vector
indices, preserving links across growth. The stored signed integer
$\pm j$ becomes Lean's pair $(j-1,\text{positive sign})$.
All indices are in $[0,k)$ and all occurrences of a given variable use
the same index. Restricting an original assignment to these names preserves
every literal. An assignment on the dense names extends to the declared
range, for instance by making every unused variable false. This proves
equisatisfiability in both directions.

## Iteration, pruning and exact events

At the start of a node the entries below `depth` give a prefix. All
entries at or above it are immaterial. A clause scan stops at the first
true assigned literal. In its absence an unassigned literal makes the
clause undecided, and otherwise the entire clause is false. Consequently
an empty clause conflicts immediately. The formula scan stops at the
first conflicting clause, and in its absence records whether any clause
was undecided. With no such clause the prefix satisfies everything,
including an empty formula. These tests agree with `scanClause` and
`scan` in [Search.lean](../formal/Search.lean), including which entries
are inspected.

A conflict excludes every completion. Success permits every completion.
At an undecided node some variable is unassigned, so depth is less than
$k$. Splitting on the next slot partitions all completions by its Boolean
value. The false child is entered first. On failure the trailing true
bits represent exhausted right children. Deleting them returns to the
nearest false bit with an unexplored true sibling. Flipping that bit
enters precisely this sibling. If no such bit remains the root has
failed. In particular, an early success returns without visiting any
remaining siblings.

This description is an induction on the recursive traversal. Each
descent initializes the newly active bit, each bit removed corresponds
to an exhausted child, and the successful exit requires no further
scans. Both hosts visit exactly the recursive nodes in the same order.
Each inspected clause and literal is counted on entry. A flip occurs
exactly when `merge` uses its right child. Stale suffix data cannot
change any test. The [scalar loop](ram/README.md) uses the same prefix
and scan invariant with explicit addresses.

There are at most $2^d$ distinct prefix nodes at depth $d$ and no
descents beyond $k$. Each conflict recovery takes at most $k+1$ tests.
The input and scans are finite, so the algorithm terminates. The
decision, positive or negative, is complete by the partition above.
Writing $H_k=2^{k+1}-1$, [Counts.lean](../formal/Counts.lean) gives

$$
N\le H_k,\qquad C\le mN,\qquad L\le\ell N,\qquad 2F+1\le N .
$$

## A sharper bound for short encodings

The product $\ell N$ can be loose for formulas whose occurrences are
mostly on distinct variables. Mark one occurrence per variable, namely
its first in input order. At depth $d$, bound actual work by considering
all $2^d$ prefixes, including ones pruned away.

* Across the entire formula at most $r$ unmarked and $k-d$ marked but
  unassigned occurrences can be inspected per prefix.
* In a clause, list its **marked assigned** occurrences in order. To reach
  the $j$-th one, every earlier member of this list must be false. Those
  $j-1$ variables are distinct and fixed by the prefix, so at most
  $2^{d-(j-1)}$ prefixes can reach it. Earlier literals elsewhere in
  the clause or earlier clauses can only reduce that number. Summing
  geometrically bounds all such inspections in the clause by $2\cdot 2^d$.

Thus, with $\sum_{d=0}^k(k-d)2^d=H_k-(k+1)$,

$$
 L\le (r+2m+1)H_k-(k+1).
$$

The [scalar control-flow analysis](ram/README.md#instruction-bound)
counts every instruction including parsing and output. Substitution gives

$$
\begin{aligned}
T &\le 85+339n+17N+22C+15L\\
  &\le 85+339n+(32+52m+15r)H_k-15(k+1).
\end{aligned}
$$

### Worst time at a fixed byte length

For $i\ge 1$, let $d(i)$ be its decimal digit count,
$S(k)=\sum_{i=1}^k(d(i)+1)$, and $b(k)=S(k)+d(k)+10$.
For $k\ge1$, the shortest valid file with $k$ used names has exactly
$b(k)$ bytes. Use the header `p cnf k 1` with LF and one positive clause
on names 1 through $k$, separated by spaces and ending in ` 0` without
a final LF. To see minimality, the declared bound is at least $k$ and
the $k$ distinct names require at least the digits of 1 through $k$.
Each literal needs a following separator, and each clause besides the
last needs a zero and a separator. The final zero is mandatory. Hence

$$
n\ge b(k)+2r+2(m-1).
$$

Set $K=K(n)=\max\{j\ge1:b(j)\le n\}$ for $n\ge b(1)$. For each
answer separately, the worst scalar time over valid files of **exactly**
$n$ bytes satisfies

$$
\boxed{\,T_{\rm worst}(n)=\Theta\big(d(K)\,2^K\big)\,}.
$$

**Upper bound.** The gap $b(i+1)-b(i)$ is at most $d(i+1)+2$.
Since $n<b(K+1)$, we have $m+r=O((K-k+1)d(K))$.
Use $(K-k+1)2^k\le 2^K$ in the previous time bound. The additive
$O(n)$ fits as $n=O(Kd(K))$. With no used names the root scan alone
suffices in $O(n)$ total time.

**Lower bound.** [dense](families.py) constructs a pair for $k\ge2$.
Write $d=d(k)$. The first clause has $d$ **additional** copies of
$x_1$ followed by $x_1,x_2,\ldots,x_k$, all positive. Append

$$
(x_1\lor x_k),\quad(x_1\lor\neg x_k),\quad(\neg x_1\lor\neg x_j).
$$

Choose $j=1$ for UNSAT and $j=2$ for SAT. This changes one digit.
The two middle clauses force $x_1$. The last clause then either conflicts
or permits $x_2$ false. In the false subtree of $x_1$ the last clause
is true, the first clause cannot conflict before $x_k$ is assigned,
and the two middle clauses remain undecided until then. Thus all
$2^k-1$ nodes of that subtree are visited. At each, the first $d+1$
literals are false and inspected. The true child of the root either
conflicts immediately or succeeds on its first child. This gives
$N=2^k+1$ for UNSAT, $N=2^k+2$ for SAT and $F=2^{k-1}$ for both.
Each literal inspection requires at least one charged scalar instruction.

With one LF per line, the header takes $9+d$ bytes, the first clause
$S(k)+2d+2$, and the three remaining clauses $d+5$, $d+6$ and 8 bytes.
The total is $a(k)=S(k)+5d+30=b(k)+4d+20$. For all large $n$ choose
$k=K-7$ so $d\ge5$. Then $b(K)-b(k)\ge7(d+1)\ge4d+20$, so
$a(k)\le n$. Increase the number of copies by
$\lceil(n-a(k))/2\rceil$ and omit the final LF if the difference is odd.
These are additional inspected literals, and every byte is counted.
The decision and node count are unchanged. Since $k=K-7$ and $d(k)$
is within one digit of $d(K)$, the lower bound follows for each answer.

Finally, summing decimal lengths gives $b(k)=k\log_{10} k+O(k)$
by comparison of $\sum_{i=1}^k\log i$ with its integral. Thus
$K(n)\sim n/\log_{10} n$. The worst time is superpolynomial and
$2^{o(n)}$ in encoded bytes while exponential in used variables.
The distinction comes from the cost of naming distinct variables in
this profile. This calculation gives no lower bound for other SAT solvers.

## Further test families

* `full` realizes $N=H_k$ for both answers. The leading positive clause
  orders the variables. Opposing units on the last variable give UNSAT.
  For SAT, a unit makes the last variable true and implications force
  every earlier variable true. Every shorter scan is undecided. See
  [Family.lean](../formal/Family.lean) and [Last.lean](../formal/Last.lean).
* `star` has distinct binary clauses without tautologies or repeated
  variables inside a clause. The clauses $(x_1\lor x_k)$ and
  $(\neg x_1\lor x_k)$ force $x_k$. Implications from $x_k$ force all
  earlier variables true, or force $x_1$ both ways in the negative case.
  With $x_1$ false, clauses $(x_1\lor x_i)$ force the remaining bits in
  sequence and the last bit conflicts either way. This subtree has
  $2k-1$ nodes. With $x_1$ true, the scan is undecided until $x_k$,
  and only the all-true leaf can succeed. All $2^k-1$ nodes of this
  subtree inspect at least the first $k-2$ literals, one per leading
  clause. Including the root gives $N=2^k+2k-1$ and $2F+1=N$.
* `deep` lists all negative literals in order and adds a negative unit
  on the last. The first false-first path succeeds at depth $k$. The root
  inspects $k+1$ literals, and the other $k$ nodes inspect two each.
  Thus $N=k+1$, $C=2(k+1)$, $L=3k+1$ and $F=0$.

## Host memory and diagnostic arithmetic

For inputs fitting the host index and allocation limits, the parsers
use linear storage. The total size of lines and tokens is $O(n)$, even
including the Python copies. The trie has at most one new node per digit,
and bounded-degree lookup and geometric vector or list growth give
linear aggregate parsing work in the usual indexed-memory analysis.
The hosts store $m+\ell$ clause and literal entries plus $k$ assignment
bytes. No recursion is needed. The C++ size check limits the magnitude
of every dense signed literal to `PTRDIFF_MAX`, so negation and
subtraction of one are safe. The decision algorithms use no counter
growing with the number of search nodes.

With diagnostics enabled, the event counters have at most
$B=O(k+\log(n+2))$ bits each. Python increments an arbitrary-precision
integer with at most $O(B)$ bit work per event and emits decimal by
repeated division by ten, $O(B^2)$ bit work per counter. C++ stores
base-ten digits, with at most $O(B)$ digit updates per increment and
amortized constant updates since carries occur at frequencies
$1/10,1/100,\ldots$. Formatting costs $O(B)$ digit operations per
counter. These costs belong to the diagnostic runs. Timing an interpreter
or compiler does not give an exact instruction ledger for those hosts.
The fixed [RAM program](ram/prefix.ram) contains no diagnostic counters
and has its own explicit instruction and space accounting.
