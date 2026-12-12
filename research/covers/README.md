# What the sizes of clause intersections determine

**Research status, 2026-12-12.** The arguments below are mathematical
proofs for a restricted information model. The scripts give finite checks.
No Lean verification or priority claim for these arguments. They leave
unrestricted SAT and P versus NP open.

## C1. How much local information suffices?

For a CNF on $k$ occurring variables with $m$ labeled clauses, let $A_i$
be the set of assignments **falsifying** clause $i$. This is a subcube,
possibly empty. Let

$$
I(S)=\left|\bigcap_{i\in S}A_i\right|,\qquad I(\emptyset)=2^k .
$$

The profile of order $d$ gives the exact $I(S)$ for each set of labels of
size at most $d$. The labels are retained, so the profile is stronger than
a histogram or the first $d$ inclusion–exclusion sums. Write $w$ for the
largest number of distinct variables in any clause. If $k=0$ or $w=0$,
singletons suffice. Otherwise the order

$$
d=\min\{m,\ 1+\lfloor\log_2 k\rfloor,\ 2+\lfloor\log_2 w\rfloor\}
$$

**with a floor of 2 when $m\ge 2$** determines every entry and the exact
number of satisfying assignments. The floor is necessary for $k=1$ since
two equal units and two opposite units can have identical singletons. For
each $r\ge3$ the order is attained by a SAT/UNSAT pair with
$k=2^{r-1}, w=k-1$, for which $d=r$. In particular, no fixed order
suffices for unrestricted widths. The statement concerns determination
from the table, without any efficiency assumption.

### Proof of sufficiency

Compare two formulas with the same profile. Suppose $S$ is an
inclusion-minimal set of labels on which their intersection counts differ.
If $r=|S|\ge3$, then the intersections on $S$ are nonempty on both
sides. Indeed, a contradiction among pins on individual Boolean variables
would already occur in a singleton or a pair. Both sides therefore
contain compatible subcubes on $S$.

Group the $k$ coordinates by their pattern of incidence among these
subcubes. Let $h_T$ count the coordinates pinned in precisely the cubes
with labels in $T\subseteq S$. In particular $I(S)=2^{h_\emptyset}$.
For every nonempty $U\subseteq S$,

$$
\sum_{T\subseteq U} h_T=\log_2 I(S\setminus U)
$$

is the same on both sides. Subtract the two systems. Writing the nonzero
integer $a$ for the difference of the two empty-pattern counts, recursive
subtraction, or the identity $(1-1)^{|U|}=0$, gives
$\Delta h_T=(-1)^{|T|}a$. There are $2^{r-1}$ patterns of each parity,
and $2^{r-2}$ of each parity containing a given label. Nonnegative
multiplicities force $k\ge |a|2^{r-1}$ and $w\ge |a|2^{r-2}$. Thus any
minimal discrepancy must occur by the stated order.

This proof is constructive. Process larger sets in order of increasing
size. An impossible singleton or pair gives a zero entry. Otherwise try
each integer $h_\emptyset$ from 0 to $k$, compute all the other counts
by the displayed equations in increasing order of subset size, and keep
only nonnegative solutions. There is a solution since the given profile
comes from a formula. Two solutions would violate the same counting
bounds, since the sums of all coordinates and of the coordinates
containing each label are already fixed by the profile. Then compute

$$
\#\mathrm{SAT}=\sum_{S\subseteq [m]}(-1)^{|S|}I(S).
$$

Each assignment violating $b$ clauses contributes $(1-1)^b$. This
recovers the answer, but the stated reconstruction visits all $2^m$
sets and stores a full table. Its partial sums may require $k+m+2$ bits
including sign. No operations on these numbers are treated as single
word instructions in a target time bound.

The alternating multiplicities are related to the minimum size of
combinatorial trades. See Ghorbani, Kamali, Khosrovshahi and Krotov,
[On the Volumes and Affine Types of Trades](https://doi.org/10.37236/8367)
(2020). The additional issue for decision is how to turn such a count
difference into zero versus positive without revealing other differences.

## C2. One hidden entry can change the verdict

For each $r\ge3$ we construct two CNFs, called F and G, with

* $k=2^{r-1}$ occurring names, $m=r+(k^2-1)/3$ clauses, and $w=k-1$,
* identical headers, clause byte lengths, and signs by literal position,
* exactly one model for F on the occurring names and none for G, and
* the same $I(S)$ for **every label set except a single set of size $r$**.

The total encoded size in [the target profile](../../MODEL.md) is
$\Theta(k^3\log k)$ bytes. Enumeration below counts only occurring
names. Including unused declared names scales all counts by the same
positive power of two.

### Core and guards

Number the core labels $0,\ldots,r-1$. F has a variable $x_T$ for
each subset $T$ of these labels with $|T|\equiv r\pmod 2$. G uses the
opposite parity. Within each side the core clause $C_i$ contains all
positive $x_T$ with $i\in T$. For any proper subset $S$ of core labels,
there are $2^{r-|S|-1}$ coordinates whose labels avoid $S$, on either
side. These are exactly the free coordinates in the intersection. The
whole core leaves the empty-set coordinate free on the even side and
no coordinate free on the odd side. Thus the two core entries are 2 and
1 in some order. Both cores alone are satisfiable.

For levels $h=r-1,r-2,\ldots,1$ call a variable active if $T$ contains
every label greater than $h$. There are $2^h$ active variables in each
formula. Divide the active variables of F into equally large sets $P,Q$
according to presence or absence of $h$. Pair the active variables from
F to G by $\phi_h(T)=T\mathbin{\triangle}\{h\}$. This exchanges the
two groups and preserves all lower bits.

At level $h$ introduce a clause for every $(p,q)\in P\times Q$.
In F the clause consists of $\neg x_p,\neg x_q$ plus all inactive
variables positively. In G use the paired negative literals and the
positive inactive variables of G. When inactive variables are false
these clauses rule out having true variables in both groups.

Two small changes save the final width unit.

1. At level 2 choose $p_*\in P,q_*\in Q$. In F add $x_{p_*}$ to each
   clause with $p\ne p_*$. Where $p=p_*$ and $q\ne q_*$ add $x_{q_*}$
   instead. In G add the images under $\phi_2$ with the same signs.
   The special pair $(p_*,q_*)$ gets no extra literal. These clauses
   still rule out simultaneous activity in both groups when inactive
   variables are false. If both groups contain true variables, choose a
   true $p_*$ if possible and otherwise any true $p$. Choose $q$ in
   the same way. The associated clause is false. This argument also
   applies with the groups exchanged in G.
2. At level 1 there is just one clause on each side. Drop the positive
   guard $x_{q_*}$ in F and $x_{\phi_2(p_*)}$ in G. Both variables
   are inactive at level 1.

### Decisions, sizes and equalities

Initially every variable is active. Inductively assume the inactive
variables are false. The core $C_h$ requires a true active variable
containing $h$. The level clauses therefore force all active variables
lacking $h$ false. This proves the hypothesis for the next level.
After level 1 clause $C_0$ requires the full set. F contains this
variable and setting it alone true satisfies every clause. G lacks it.

Each core width is $k/2$. Level $h$ has $4^{h-1}$ clauses of width
$k-2^h+2$ before the changes. After the changes the last two levels
reach maximum width $k-1$. The total clause count follows by a
geometric sum. For large $k$, level $r-2$ alone has $k^2/16$ clauses
of width at least $k/2$. Giving the $k$ names consecutive integers all
of the same decimal length $\Theta(\log k)$ proves the size statement.
The same labels have the same signs and widths on both sides.

Consider any intersection involving a level clause.

* A clause at level $h\ge2$ can be falsified only with every inactive
  variable false and one true variable from each group. Thus its
  falsifying cube is disjoint from the falsifying cubes of all $C_j$
  with $j\ge h$. Two distinct levels at least 2 are incompatible,
  since the higher requires a true variable that the lower pins false.
* If all selected level clauses belong to one $h\ge2$, the only core
  clauses that can coexist have labels below $h$. On setting all inactive
  variables false, $\phi_h$ identifies every selected level clause and
  every remaining core clause coordinate by coordinate. Intersection
  sizes agree.
* Falsifying the final clause sets both of its active variables true,
  one carrying label 0 and the other lacking it. Together they hit every
  core. They leave only the dropped guard free. Every level above 2
  requires a true variable outside the four level-2 variables, impossible
  here. At level 2 the only clause whose falsification can coexist is
  the special pair. In F, all $q\ne q_*$ are false and the extra
  $p_*$ literal blocks all $p\ne p_*$. In G the same conclusion follows
  because all images of $p\ne p_*$ are false, and the extra image of
  $q_*$ is true for $p=p_*,q\ne q_*$. The special pair fixes the sole
  remaining free variable true on either side.

This handles arbitrary intersection sizes and proves that precisely the
whole-core entry differs.

### Consequence for nonadaptive schedules

Suppose a fixed list of profile entries is chosen using only the common
sizes $n,k,m,w$ and header, before seeing any entry or per-clause details.
Any missed $r$-subset can be made the core by permuting clause labels.
Every queried answer then agrees between F and G. Exact decision in
this access model requires at least $\binom{m}{r}$ queries. Since
$m=\Theta(k^2)$, $n=\Theta(k^3\log k)$ and $r=1+\log_2 k$,
this is $n^{\Omega(\log n)}$. The argument does not apply to an
adaptive list. For example, singleton sizes give useful clues on these
particular formulas.

## C3. Adaptive access still has a quadratic obstruction

Consider an algorithm whose only access to the variable incidences is
through $I(S)$ for arbitrary chosen label sets. Give it the complete
encoded size, header, number of occurring names, sign and identifier
length at each position, and even the signed name histograms by position
within each sign class. Permit unlimited computation between queries.

For every $d\ge3$ there are instances with $m=2^d$ clauses of width
$d$ on $d+1$ variables requiring at least

$$
Q_d=\sum_{t=0}^{d-1}\left[
\binom dt\binom d{t+1}-\max\left(\binom dt,\binom d{t+1}\right)
\right]
\ \ge\ \binom{2d}{d-1}-2m
$$

distinct pair queries in the worst case. This is
$\Omega(m^2/\sqrt{\log m})$ by the central binomial estimate. The
last inequality follows by binomial convolution and summing both
terms instead of their maximum. Here
$n=\Theta(m d\log d)$. Even counting only probes, the order is
superlinear in encoded bytes.

**Construction.** Take $d-1$ prefix bits and two selector variables
$u,v$. For every prefix string $a$ and bit $b$, add the clause falsified
by prefix $a$ and selector value $b$. Use selector $u$ if $a$ starts
with zero, $v$ otherwise. Each cube has size two, the cubes are disjoint
and the formula is UNSAT. Use equal-length decimal names, with both
selector names largest. Sort each clause with positives first, then
negatives, in increasing absolute name within each group. The label
class $L_t$ with $t$ negative literals has size $\binom dt$.

For any $1\le t\le d-2$ choose two prefixes of weight $t$ with different
first bits. Swap the two selectors in the clauses for $b=0$, leaving
the $b=1$ clauses unchanged. The corresponding positive selector slots
coincide, preserving even the stated histograms. For each changed prefix
the two cubes now overlap on one point and leave one point uncovered.
All other pairs still have empty intersection and all triples remain
empty. The modified formula has exactly two models. Neither version
uses repeated clauses.

**Adversary.** Answer every query according to the disjoint cover.
The answers and all supplied metadata are invariant under arbitrary
permutations within each $L_t$. If two vertex-disjoint pairs between
$L_t$ and $L_{t+1}$ remain unqueried, assign the two prefixes just
described to their endpoints by these permutations. The modified
instance is then indistinguishable. Thus, for each $t$, the unqueried
bipartite graph can have matching number at most one. All its edges
then share one endpoint. To see this, fix an edge and observe that
edges through its two different endpoints, apart from the fixed edge,
would themselves be disjoint. At most the larger class size can
remain. The endpoint cases $t=0,d-1$ contribute zero to $Q_d$.
Summing the disjoint groups of pairs proves the lower bound, also
for adaptive deterministic queries.

For $d=9$, the generated files have $n=17,165$ bytes and the bound is
43,122 pair queries, compared with $2n+10=34,340$. The information
restriction is essential. A program scanning the original literals could
see which selector occurs, outside this query model. The result gives
no unrestricted RAM lower bound.

## Reproduction

Run from this directory with CPython 3.12.14, no dependencies, no
randomness and assertions enabled.

```sh
python3 trade.py | diff -u trade.txt -
python3 adaptive.py | diff -u adaptive.txt -
python3 trade.py --emit 5 sat
python3 trade.py --emit 5 unsat
```

* [trade.py](trade.py) checks all assignments on the occurring names and
  all labeled intersections below order $r$ for $2\le r\le5$. The
  $r=2$ case uses the unmodified one-level construction. At $r=5$ the
  checks cover 65,536 assignments per side and 2,676,766 label sets.
  For $6\le r\le9$ it checks the level permutations and final exception
  instead of enumerating all assignments. See [trade.txt](trade.txt).
* [adaptive.py](adaptive.py) enumerates every eligible pair of prefixes
  at $3\le d\le7$, compares the metadata, the exact singleton and pair
  entries, and all assignments. It constructs the baseline and tabulates
  the query bound and bytes through $d=15$ in [adaptive.txt](adaptive.txt).
* Both scripts use Python integers for finite verification. They are
  research generators and tests. Neither supplies a general linear SAT
  procedure. The exposed individual identifiers in a real input are
  precisely where a stronger approach could use more information.
