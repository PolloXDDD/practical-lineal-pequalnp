# When separate summaries lose a conflict

**Status** — A mathematical argument for a restricted obstruction. No
unrestricted SAT lower bound, Lean verification of this argument, or
priority claim. The input and cost conventions are in [MODEL.md](../../MODEL.md).

## Hypothesis and result

Suppose two CNFs share a boundary of Boolean variables. Can we decide
compatibility by projecting away the private variables, summarizing the
two relations independently and partitioning troublesome cases by parity
tests? The following version fails even if the partition, certifying
method and side to compile can depend on the instance and the branch.

Let $N$ be sufficiently large. There are pairs of width-at-most-three
CNFs with $O(N)$ literal occurrences, $n=O(N\log N)$ encoded bytes and
$5N+1$ boundary bits whose conjunction is UNSAT. Write $R_0,R_1$ for
their projections. Cover the boundary cube with any collection of
nonempty affine subspaces over $\mathbb F_2$, called cells. Overlap is
allowed. The leaves of a tree of adaptive parity tests are a special
case. In each cell $A$, try any of these methods of ruling out
compatibility.

1. For each side retain all equations of degree at most $\lfloor N/2\rfloor$
   over $\mathbb F_2$ valid on $A\cap R_b$. Test whether the two resulting
   supersets inside $A$ are disjoint. This includes checking the possible
   joint values of any $\lfloor N/2\rfloor$ affine bits at a time.
2. Test whether probability distributions on the two sides inside $A$
   can match every ordinary real moment through degree $\lfloor N/64\rfloor$.
   Disjoint moment sets certify conflict. More generally use any chosen
   real features whose **combined** Fourier support, including the
   constant, has at most $2^{N/2}$ characters.
3. Provide a decomposable negation normal form (DNNF) agreeing with
   either $R_b$ throughout $A$, with arbitrary behavior outside $A$.
   Grant the remaining compatibility check for free. This covers a pair
   of disjoint DNNF supersets in $A$, since our two sides partition $A$.
   DNNF permits arbitrary OR gates and AND gates with disjoint child
   variable sets, with literals and constants at leaves.

**Claim.** Every cover certifying conflict in this model has
$\exp(\Omega(N))$ cells or a DNNF with $\exp(\Omega(N))$ gates and wires.
The first two tests both fail on every cell of codimension less than
$N/2$. Adding the equations in test 1 to test 2 does not help on those
cells. The lower bound counts explicitly represented cells, even if
several use a shared circuit. It does not count the size of a program
that reasons about a whole family of cells symbolically.

## Construction

Take a simple graph $H$ on $N$ vertices with maximum degree 12 such that
every cut with both parts of size at least $N/3$ has a crossing matching
of size at least $\beta N$, with $\beta=1/240$.

For existence choose six independent uniform permutations of the
vertices. Join each vertex to each of its images, ignoring loops and
merging parallel edges. For disjoint sets $S,T$ with $N/3\le |S|\le N/2$
and $|T|\le N/20$, the chance that all six images of $S$ lie inside
$S\cup T$ is at most $(11/20)^{6|S|}$ by sampling without replacement.
There are at most $3^N$ pairs. Since $3(11/20)^2<1$, a choice exists
where every such $S$ has more than $N/20$ outside neighbors. Choose one
crossing edge per neighbor and keep one per distinct endpoint in $S$.
At most 12 chosen edges shared each such endpoint. This proves the
matching claim. The argument is existential. A randomly generated graph
used for a test need not have this property.

Use disjoint bit vectors $x,u,v,w$ of lengths $2N+1,N,N,N$, respectively.
Define

$$
G(w)=\bigwedge_{\{i,j\}\in E(H)} (w_i\lor w_j),\qquad
F=[|x|>N]\oplus \bigoplus_{i=1}^N(u_i\land v_i)\oplus G(w).
$$

Here $|x|$ is Hamming weight. Each side has private gates computing $F$
and asserting $F=b$. Encode every binary gate by constant-size CNF
equivalences, giving a unique extension for each boundary input before
the final assertion. Majority takes $O(N)$ gates. Add pairs of binary
counts in a balanced tree padded with zeros. Level $j\ge 1$ uses
$O(jN/2^j)$ gates, and comparing the final count with $N$ takes
$O(\log N)$ gates. The other blocks take $O(N)$ gates. Thus the
projections are exactly $R_b=\{F=b\}$. Opposite assertions conflict,
and two equal assertions are satisfiable. Both outcomes have short
proofs if we can compare the private circuits directly.

## What the summaries forget

**Coordinate projections.** Before any branch, fixing at most $2N+1$
coordinates leaves both answers possible. To force the XOR one must
force each independent block. Majority needs at least $N+1$ fixed
coordinates. The inner product needs at least one bit fixed in every
pair, and $G$ is nonconstant. These requirements total at least $2N+2$.

**Equations.** Over any field, a polynomial of degree at most $N$ zero
on $R_b$ is zero on the cube. Fix $u,v,w$. The allowed $x$ are all
vectors of weight at most $N$, or their complements. Complement inputs
if necessary and multilinearize via $x_i^2=x_i$. Evaluation at the
indicator of each set $S$ of size at most $N$ sums the coefficients on
subsets of $S$. Induction on size forces all coefficients to vanish.
This applies to each fixed triple.

Inside an affine cell of codimension $r$ over $\mathbb F_2$, multiply
any equation by the cell indicator, a product of $r$ affine factors.
The previous argument shows that every equation of degree at most
$N-r$ over this field true on one side of the cell is true on the whole
cell. The indicator of any prescribed joint outcome of $d$ affine bits
has degree at most $d$, so no such attainable outcome for $d\le N-r$
can be missing from either side. For coordinate cells only, the
indicator argument works over every field.

**Moments.** Set $f=(-1)^F$ and use characters
$\chi_a(z)=(-1)^{a\cdot z}$ on all boundary bits $z$. Every Fourier
coefficient of $f$ has absolute value at most $2^{-N}$. Indeed, summing
$(-1)^{u\cdot v+p\cdot u+q\cdot v}$ over $v$ leaves only $u=q$, so the
normalized coefficient of the inner-product block has magnitude
$2^{-N}$. The independent factors have coefficients bounded by one.
This bound still holds with $w$ fixed and the remaining inputs uniform.

On a codimension-$r$ affine cell, every correlation of $f$ with a
character under the uniform distribution has magnitude at most
$2^{r-N}$. Expand the indicator of the $r$ equations as a product of
factors $(1\pm\chi_a)/2$ and divide by the cell probability $2^{-r}$.
The same argument applies to the nonempty slice after fixing $w$, whose
codimension in the remaining bits is at most $r$.

Take $r<N/2$. Restricted characters on the cell are orthogonal under
its uniform distribution except for those equal up to sign. Remove
duplicates up to sign. Project $f$ onto the span of the chosen
characters, including the constant. Call the projection $p$. By the
correlation bound, $|p|\le 2^{N/2}2^{r-N}<1$ everywhere. Thus $f-p$
has the sign of $f$, is orthogonal to every chosen feature and has
mean zero. Its positive and negative parts, normalized by their common
mass, are distributions on the two different sides with matching feature
expectations. In particular, all monomials of degree at most
$d=\lfloor N/64\rfloor$ use characters on at most $d$ coordinates.
Their combined support satisfies

$$
\sum_{j=0}^d\binom{5N+1}{j}
\le 64^d(1+1/64)^{5N+1}
\le 2^{6N/64}e^{6N/64}<2^{N/2}.
$$

These are moments of the shared bits. The argument does not cover
constraints mixing private variables from opposite sides.

## Why many branches or a large DNNF remain necessary

**One distribution controls both costs.** Sample an independent vertex
set $I$ of $H$ with probability proportional to $(1/12)^{|I|}$. Give
vertices of $I$ independent fair bits and set all other $w_i=1$. Thus
$G=1$. Choose all $x,u,v$ independently and uniformly. Write $\mu$ for
this mathematical distribution and $\gamma=1/74$. Its use in the proof
requires no efficient sampler.

Every rank-$r$ affine system has probability at most $e^{-\gamma r}$.
Choose $r$ linearly independent columns of its matrix. Conditional on
$I$, each free column among these pivots contributes a factor at most
$1/2$ to the joint probability, by linear independence. Nongraph bits
are always free. For the graph pivots $P$ it remains to bound
$\mathbb E\,2^{-|I\cap P|}$. Reweight one pivot at a time by halving its
activity, meaning its multiplicative weight when included. An unprocessed
pivot has inclusion probability at least

$$
\frac{1/12}{(1+1/12)^{12}+1/12}\ge 1/37 .
$$

Indeed, delete the pivot and its neighbors. Relative to the remaining
weighted independent sets, including the pivot contributes exactly
$1/12$ times their total weight. Excluding it contributes at most
$(1+1/12)^{12}$ times that weight by allowing all choices on neighbors.
The ratio of successive total weights on halving is at most $1-1/74$.
Multiplying the ratios proves the bound. In particular, requiring any
$k$ specified $w$ bits to be one costs probability at most
$e^{-\gamma k}$.

**Rectangles.** A rectangle is a product of two sets of assignments on
complementary parts of $w$. If each part has size at least $N/3$ and
the rectangle is contained in $G=1$, then its probability under the
graph marginal is at most $e^{-\gamma\beta N}$. For each crossing edge,
one endpoint is always one. Otherwise one can combine a zero at each
endpoint. The matching gives at least $\beta N$ distinct fixed bits.

A DNNF on $w$ of total size $s\ge1$ has its satisfying set covered by
$O(Ns)$ such balanced rectangles, before requiring containment in $G$.
For completeness, make the gates binary and add missing variables by
conjoining tautologies $w_i\lor\neg w_i$ on OR inputs and at the root.
This preserves decomposability, costs $O(Ns)$, gives full root support
and makes both OR children have the same support as their parent.
For each satisfying assignment follow a true child at OR and both
children at AND. In this trace descend to the larger child at each
AND until the support first has size at most $2N/3$. This support has
size at least $N/3$. Each such gate supplies a rectangle. On its
support take its satisfying assignments and on the complement take
all outside assignments occurring in a true trace through that gate.
Any pairing still satisfies the root by following that path and keeping
all off-path AND siblings true by decomposability. These rectangles
cover all satisfying assignments.

Intersecting a rectangle with $r$ affine equations splits it into at
most $2^r$ rectangles on the same cut. For each value of the vector of
left contributions to the equations, the right contributions are
determined. This handles cells that couple distant variables.

**One shallow cell.** Suppose $r<N/2$ and a DNNF of size $s$ agrees
with $R_b$ on $A$. Given any fixed $w$ in the support of $\mu$, if
the slice of $A$ is nonempty, at least a quarter of that slice lies
in $R_b$ by the inner-product correlation bound. Thus
$\mu(A\cap R_b)\ge\mu(A)/4$.

Now fix $x,u,v$. On this slice $R_b$ requires either $G=0$, which has
zero graph probability, or $G=1$. In the latter case the restricted
DNNF still has size at most $s$, and its accepted points inside $A$
are covered by $O(Ns)2^r$ balanced rectangles inside $G=1$. Average
over the fixed bits to get

$$
\mu(A)\le O(Ns)\,2^r e^{-\gamma\beta N}.
$$

**Finish.** Put $\delta=\gamma\beta/2$. Cells of codimension at least
$\delta N$ have mass at most $e^{-\gamma\delta N}$. In every shallower
cell tests 1 and 2 fail, and the DNNF bound gives mass at most
$O(Ns)e^{-\gamma\beta N/2}$. If $L$ is the number of cells and $S$
the largest circuit size, with $S\ge1$, covering the entire cube forces

$$
1\le L\left(e^{-\gamma\delta N}+O(NS)e^{-\gamma\beta N/2}\right).
$$

Consequently $\max(L,S)=\exp(\Omega(N))$, which is also
$\exp(\Omega(n/\log n))$ for the stated encoding. The constants here
are small and give no practical crossover prediction.

## Interpretation and prior work

This refutes the specified summary strategy. Equal private circuits
can be identified structurally, bypassing the split. Reordering or
interleaving the gates, allowing arbitrary nondecomposable circuits,
or proving conflict without covering the boundary by the specified
local certificates lies outside the argument.

The majority component uses an elementary algebraic immunity argument.
See [Li and Qi on symmetric Boolean functions](https://arxiv.org/abs/cs/0511099)
for related results over the binary field. The graph component builds
on the expander method of [Bova, Capelli, Mengel and Slivovsky](https://arxiv.org/abs/1411.1995).
The purpose here is to test these summaries together under affine
conditioning and adaptive choice of method. All ingredients needed for
the stated restricted bound are proved above.
