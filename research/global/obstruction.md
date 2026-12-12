# When affine changes of coordinates cannot keep a SAT tensor small

**Status · 2026-12-12.** Mathematical result for a particular family of
algorithms. No Lean verification or claim of priority. The construction
is existential, and all probability arguments below are for proving that
hard inputs exist. The candidate solver is deterministic.

## Question and result

The [prefix rank argument](../algebra/rank.md) allows arbitrary encoding
of one input prefix but restricts how its coordinates are used. A different
approach maintains the whole current solution set by multiplying clause
indicators and refactoring the result. Give the algorithm full access to
the formula, unbounded algebraic degree, any variable order, any invertible
affine change of Boolean coordinates, and any binary tree on the resulting
coordinates. Can ranks on the tree remain small until the decision?

A **tensor** here is a function from all Boolean assignments to a field.
Its support is the set of nonzero entries. At an edge of the tree, use
the two sets of coordinate leaves as row and column bits. The resulting
matrix rank is the *flattening rank*. A tree tensor network with an index
of dimension $r$ across this edge has rank at most $r$, since fixing each
index value gives one outer product. Call the largest edge rank the width.
Any invertible local changes of the two-dimensional bases at the leaves
preserve these ranks. The global affine coordinate change is over
$\mathbb F_2$, independent of the field used for the entries.

**Theorem.** For unbounded $m$ there exist minimally unsatisfiable CNFs
$F$ with width at most three, $\Theta(m)$ variables, clauses and literal
occurrences, and $n=\Theta(m\log m)$ bytes under [MODEL.md](../../MODEL.md).
For **every** nonempty set of $s+1$ deleted clauses, cover the solutions
of the remaining CNF by the supports of any finite list of tensors. Their
union must be exactly that solution set. Each tensor can use its own
affine coordinates, tree, field, and arbitrary nonzero weights on its own
support. If their widths are $r_i$, then

$$
\sum_i r_i \ \ge\ 2^{m/48-8-3s}.
$$

The one-clause deletion describes the state just before the last
conjunction, in **any** sequential clause order. The lower bound is
exponential even for $s\le m/300$, so deferring a small batch of clauses
does not repair this approach. It is also a lower bound for representing
all solutions of satisfiable formulas in the family. It concerns explicit
low-width representations. The full unsatisfiable formula has the zero
tensor, and these particular circuits have a short direct proof of conflict.

## 1. Bounded-weight parity checks with spread-out codewords

We first construct a binary linear code $C$ of dimension $m$ on $O(m)$ bits.
Its parity equations have at most ten terms. We use a distribution on
linear forms $L$ of at most 68 terms such that every nonzero $h\in C$
satisfies

$$
|\mathbb E_L(-1)^{L(h)}| \le 1/64.
$$

Here are details so no coding theorem is required. Let $\ell$ be a large
multiple of ten. For each of nine independent random permutations of
$\ell$ positions, divide the permuted list into consecutive blocks of ten
and require even parity in every block. The resulting code has dimension
at least $\ell/10$. For a support of even size $j\le\ell/32$, even parity
on each block permits a pairing of the support inside blocks. There are
at most $j^{j/2}$ pairings. For a fixed pairing, sequentially exposing the
two positions of each pair gives a conditional probability at most
$9/(\ell-j)$ of sharing a block. Odd weight is impossible. A union bound
for weight $j$, putting $a=j/\ell$, gives

$$
\binom{\ell}{j}\left(\frac{9j}{\ell-j}\right)^{9j/2}
\le \left[\frac{e}{a}\left(\frac{9a}{1-a}\right)^{9/2}\right]^j
\le (1/2)^j .
$$

The bracket increases on this interval and its square at $1/32$ is
bounded by $(88)^2(9/31)^9<1/4$, since $e<11/4$. The sum from $j=2$
is less than one. Choose a code avoiding all these nonzero weights.
The all-ones vector belongs to it, so complements show that every
word except zero and all-ones has weight between $\ell/32$ and
$31\ell/32$. Fix the first position to zero and delete every position
now identically zero. This gives $C$ with $m\ge\ell/10-1$ and no
identically zero coordinates. Use the **original** positions to sample
68 times independently with replacement. XOR the sampled bits, skipping
the removed zeros and cancelling repeats in pairs. The absolute bias is
at most $(15/16)^{68}<1/64$ by independence. Every retained coordinate
of a uniform codeword is a fair bit.

We will need an independent parity basis $H_1,\ldots,H_r$ for $C^\perp$.
Deleting the zero positions from the old checks gives a spanning set
of width at most ten, as follows by extending words by zeros. If a check
contains a proper nonempty support of a dual codeword, split it into
that check and the disjoint remainder, also a dual codeword. Repeat to
minimal supports and retain a basis. Every row has between two and ten
terms. On its support the projection of $C$ consists of **all** even
patterns. Otherwise, by linear algebra an additional independent equation
would hold on this support, contradicting minimality. The syndrome map
$x\mapsto(H_1(x),\ldots,H_r(x))$ is onto. On the coset with just syndrome
bit $j$ set, the projection onto row $j$ therefore consists of all odd
patterns. In each case the uniform distribution projects uniformly.

## 2. A graph with few parallelograms

Choose $M=\lceil7m/4\rceil$ independent pairs $L_j,R_j$ of independent
forms from the previous distribution. We seek the graph

$$
S=\{(u,Y(u)):u\in C\},\qquad Y_j(u)=L_j(u)R_j(u)
$$

with few proper ordered parallelograms. Such a parallelogram consists of
four distinct points summing to zero over $\mathbb F_2$. Its input parts
are $u,u+h,u+v,u+h+v$ with $h,v$ linearly independent. The condition in
coordinate $j$ is

$$
L_j(h)R_j(v)+L_j(v)R_j(h)=0.
$$

For one pair, the two independent vectors
$(L(h),L(v))$ and $(R(h),R(v))$ each have four pattern probabilities
$p_z$, $z\in\mathbb F_2^2$. Write $a,b,c$ for the biases of $L$ at
$h,v,h+v$. Then $4p_{00}=1+a+b+c$ and
$4\sum p_z^2=1+a^2+b^2+c^2$ by expanding the four probabilities.
The determinant is one exactly on two distinct nonzero vectors. Its
sign $(-1)^{\det}$ has expectation

$$
1-2\left((1-p_{00})^2-\sum_{z\ne0}p_z^2\right)
=\tfrac14+\tfrac{a+b+c}{2}
 +\tfrac{a^2+b^2+c^2}{2}-\tfrac{(a+b+c)^2}{4}
<0.28 .
$$

Hence the probability of zero determinant is at most $16/25$. This uses
only the three bias bounds and permits correlations between the evaluations
of a single form. The expected number of proper ordered parallelograms is
at most

$$
2^{3m}(16/25)^M\le 2^{15m/8},\qquad (16/25)^{14}<2^{-9}.
$$

Fix forms attaining the bound. Including degenerate ordered quadruples
raises the bound to $4\cdot2^{2m}$, since there are at most three pairings
of equal points. An injective affine image of $S$ preserves both counts.

## 3. Rank from a sparse set of rectangles

Suppose a tensor has support $U$ contained in an injective affine image
of $S$. The affine map is defined on the $D=m+M$ dimensional space
$C\times\mathbb F_2^M$, including off-graph points. Compose with the
algorithm's chosen affine change, and select $D$ coordinate functions
whose linear parts are a basis on this space. Give their leaves weight one
and all others zero. A binary tree has an edge with both weights between
$D/3$ and $2D/3$ for large $D$. Root the tree on an edge and descend toward
the heavier child until its weight first falls to at most $2D/3$.

On this cut, fixing either side leaves at most $2D/3$ free dimensions.
A fibre of size $B$ has at least $B^4/2^{2D/3}$ ordered quadruples summing
to zero, by Cauchy–Schwarz on frequencies of the sums of ordered pairs.
These quadruples are counted in the graph bound. Hence every row and
column contains at most

$$
B_{\max}=(4\cdot 2^{2m+2D/3})^{1/4}\le 2^{23m/24+2/3}
$$

support entries. Let $I=|U|\le 2^m$. Among all ordered pairs of support
entries count those for which both cross entries are also in the support.
Include pairs with themselves. Distinct rows and columns give a proper
ordered parallelogram, with the order fixed by the two diagonal entries.
Pairs sharing a row or column contribute at most $2I B_{\max}$. Thus
the count satisfies

$$
P\le 2^{15m/8}+2I B_{\max}\le 2^{47m/24+3}.
$$

For $I>0$ choose a uniform random ordering of the entries and keep each
entry that comes first among all its counted partners, including itself.
The expected number kept is the sum of reciprocal partner counts, at
least $I^2/P$ by Cauchy–Schwarz. No two kept entries are partners. They
therefore select distinct rows and columns and a square submatrix $A$ with
nonzero diagonal and $A_{ij}A_{ji}=0$ for all $i\ne j$. Its entrywise
product with its transpose is invertible diagonal. The rank of an
entrywise product is at most the product of ranks, by expanding outer
products. Over **every field** the original flattening consequently has

$$
\operatorname{rank}\ge I/\sqrt P \ge I\,2^{-47m/48-3/2}.
$$

For empty support the last bound holds trivially. This proof needs only
a balanced cut on the chosen coordinate basis. No assumption about a
small number of physically stored wires enters the count.

## 4. An UNSAT instance with no cheap final clause

Make the retained coordinates of $x$ free input variables and introduce
three additional free bits $g,h,t$. Enforce each $H_j(x)=0$ by a chain of
binary XORs up to its penultimate term and equality to its last term. For
two terms use just equality. Make two separate copies of the following
gates, sharing only $x,g,h,t$.

1. For every $j$ compute $a_j=g\oplus L_j(x)$ and
   $b_j=h\oplus R_j(x)$ by XOR chains starting at the corresponding
   guard bit. Use the guard wire directly for an empty form. Compute
   $y_j=a_j\land b_j$.
2. Accumulate $t\oplus y_1\oplus\cdots\oplus y_M$ using binary XOR gates.
   In the **second** copy continue the chain by XORing the raw coordinates
   in the support of $H=\bigoplus_i H_i$, after cancelling repeats.

Require the two final outputs to differ. Each gate has a fresh output
variable. For XOR forbid the four incorrect triples by four clauses.
For $y=a\land b$ use $(\neg a\lor\neg b\lor y),(a\lor\neg y),
(b\lor\neg y)$. Equality and inequality each forbid two pairs. This
construction uses $O(m)$ gates because each form and row has bounded
length. It has $\Omega(m)$ distinct outputs and clauses. Numbering
consecutively gives the stated byte size. All checks holding implies
$H(x)=0$, so the two outputs agree. This proves UNSAT.

Delete any one clause $c$. The following list identifies **all** possible
solutions. Each unaffected gate is deterministic. For an affected gate the
wrong output is necessary, since the correct value would satisfy the whole
UNSAT formula. The listed probabilities are over uniform $x$ in the stated
coset and independent fair guards.

* **Parity row $i$.** The final disagreement requires $H(x)=1$. All other
  rows hold, so $x$ lies in the coset with just syndrome bit $i$ set. If
  $c$ is in a row XOR, the two prescribed input bits occur with probability
  $1/4$ by the uniform odd projection. The gate's input prefix omits at
  least the last raw bit, so its prior parity and next bit are independent.
  The wrong output propagates to the final equality and repairs the odd
  parity. If $c$ is in the equality, the prescribed mismatch has probability
  $1/2$. All row wires are then determined.
* **An XOR in $a_j$ or $b_j$.** Here and below $x\in C$. The omitted
  triple fixes a guard-masked prefix and a raw bit, of joint probability
  $1/4$. The wrong output propagates to the end of the chain. It changes
  $y_j$ exactly when the other AND input is one, of conditional probability
  $1/2$ due to the other independent guard. This change is necessary and
  sufficient for the final mismatch.
* **An AND.** Its long clause permits the fault on input $11$. Its short
  clauses individually permit it on $01$ or $10$. Each pair occurs with
  probability $1/4$ by the two guards. The flipped output propagates.
* **An accumulation XOR.** The accumulator includes $t$, so is fair and
  independent of the other operand. That operand is a raw bit or $y_j$.
  Either prescribed value has probability at least $1/4$. Thus the fault
  is possible with probability at least $1/8$ and propagates to the end.
* **The final inequality.** The prescribed equality occurs with probability
  $1/2$ by $t$.

In particular the CNF is minimally unsatisfiable. For each $c$, fix a
single guard triple giving at least $2^{m-3}$ solutions after deletion,
which exists by averaging. Put $x=u+v$ with $u\in C$ and a fixed coset
representative $v$ from the cases above. On this slice the entire set
of solutions lies in an injective affine image of $S$. To see this, a
healthy AND evaluates to

$$
(L_j(u)+\lambda_j)(R_j(u)+\rho_j)=
Y_j(u)+\lambda_j R_j(u)+\rho_j L_j(u)+\lambda_j\rho_j
$$

for constants incorporating the coset and guards. A fault in an AND or
its inputs changes this value by exactly one on the allowed inputs.
Every other wire uses affine operations, with any prescribed single
XOR fault implemented by adding one at its gate. These expressions
extend affinely to the entire parameter space by treating the $Y_j$
as independent inputs. They are injective there, since $x$ recovers
$u$ and the healthy copy's AND wires then recover every $Y_j$. The
necessity of the faults rules out stray auxiliary assignments outside
the image. Merely finding many desired solutions would not have sufficed.

## 5. Restricting back to the hard slice

For $s+1$ deleted clauses choose one of them as $c$. Multiply each covering
tensor by the indicators of the other $s$ deleted clauses and the guard
triple just chosen for $c$. Supports of the products cover exactly the
slice in section 4. There is no cancellation between different covering
supports. In affine coordinates a test of $q$ original bits has flattening
rank at most $2^q$ on **any** cut. Each row of its matrix is determined
by the $q$ left-side contributions to the tested affine forms.

Apply section 3 separately to each product on its own tree and chart. If
its support size is $I_i$, then by the entrywise product bound

$$
2^{3s+3} r_i \ge I_i 2^{-47m/48-3/2}.
$$

Sum over the cover and use $\sum I_i\ge2^{m-3}$ to obtain the theorem.

## Consequences and limits

* If exact intermediate products use a **common** affine chart and variable
  tree, an arbitrary binary clause-merger tree also has a large intermediate.
  Pick a shallowest leaf of depth at most $\log_2 |F|$, where $|F|$ counts
  clauses. The pointwise product of all sibling states on its path has
  exactly the one-deletion support. The product of their widths is at least
  $2^{m/48-8}$, so one is $2^{\Omega(m/\log m)}$. With unrelated charts,
  the same product-of-widths step would lack a common cut.
* A related obstruction applies to DNNFs in any one affine coordinate
  system. Smooth the circuit and take the rectangle cover as in
  [the earlier structural argument](../structure/affine-covers.md).
  Measure the balanced supports by the coordinate basis in section 3.
  Each rectangle has rank one on its own balanced cut before applying
  the $s$ clauses and guard tests. The same sum gives exponentially
  many rectangles for $s\le m/300$. Smoothing costs a factor at most
  linear in the number of coordinates. For each chart choose one basis
  for the fixed slice before forming the rectangles.
* These bounds apply to explicit rank dimensions or explicit rectangle
  covers. They allow safe overlap of supports, including splitting into
  affine branches. Arbitrary cancellations **between** different charts
  outside the target support, compact implicit networks, gate reasoning,
  and directly computing a scalar without representing the solution set
  are outside the theorem. Small rank alone would not prove a fast
  construction or control coefficient sizes.
* [The accompanying counter](README.md) takes a different route.
  It computes a scalar by signed quadratic sums and solves this whole
  family, even after bounded clause deletions and signed permutations,
  in polynomial time. An explicit exponential example for the counter
  has no residual clauses. The two results concern different algorithms.

## Background

The ingredients include [Gallager's parity-check codes](https://doi.org/10.1109/TIT.1962.1057683),
the [fooling-set rank bound](https://arxiv.org/abs/1208.2920),
[tensor-train decomposition](https://doi.org/10.1137/090752286)
and [counting by tensor networks](https://arxiv.org/abs/1805.00475).
The proof above is self-contained. A complete priority search has not been
made. The exact algorithm, checks and experimental limits are indexed in
[the research notes](README.md).
