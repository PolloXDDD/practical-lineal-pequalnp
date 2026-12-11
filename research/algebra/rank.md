# Limits of low-degree continuation after reading a prefix

**Status on 2026-12-11** — proved below for specific algebraic summaries.
The finite checks test the CNF constructions. This does not give a lower
bound for ordinary SAT algorithms.

## Candidate A1

Split the clauses into two lists A and B. Encode A by an arbitrary vector
$u(A)\in K^d$ over one field. After seeing B, compute one or more polynomials
of total degree at most $r$ **in those d coordinates**, with coefficients
chosen arbitrarily from B. Decide by testing whether the entire polynomial
output vector is zero. Both choices of which decision zero means are allowed,
one fixed choice per algorithm. This includes linear continuation with an
affine offset and many proposals for multiplying summaries in a field algebra.
The prefix encoder need not be linear, canonical, efficient or even computable.
After the split there is no other access to A.

**Result.** For every $k\ge2$ there are families with $n=\Theta(k\log k)$
bytes in [the repository format](../../MODEL.md) requiring

$$\binom{d+r}{r}-1\ge 2^k.$$

For Boolean-valued coordinates the left side can be reduced to
$\sum_{i=1}^{\min(d,r)}\binom{d}{i}$. In particular an affine continuation
requires at least $2^k$ field elements in the explicit summary. With
$d\le k^a$ for fixed $a>0$, the degree must be $\Omega(k/\log k)$, since
the number of monomials is at most $(d+1)^r$. All inputs within each family
have the same header, prefix length and suffix length, including the baselines.

### Two orientations of the zero test

Use pairs of variable identifiers $2i,2i+1$ for $1\le i\le k$. Both
identifiers within each pair have the same decimal length. The highest
declared identifier is $2k+1$. Unused variables do not affect decision.
The header belongs to the prefix.

* **Nonzero means SAT.** Prefix $A_x$ pins each pair to $(x_i,1-x_i)$
  by two units. Suffix $B_y$ does likewise for y. Their conjunction is
  satisfiable exactly for $x=y$. For a baseline $A_*$ use the all-zero
  prefix, but replace its second unit by the negation of the first, so
  that every suffix yields UNSAT.
* **Nonzero means UNSAT.** Prefix $A_x$ contains the positive clause on
  all $2k$ variables and k negative units forbidding identifier
  $2i+1-x_i$. Suffix $B_y$ forbids $2i+y_i$ by k negative units.
  An available variable in the positive clause exists exactly when
  some pair has $x_i\ne y_i$. For a baseline $A_*$ use the all-zero
  prefix but replace the second negative unit by a duplicate of the first.
  The second pair now always has at least one available variable.

Fix y. Pick one output coordinate $p_y$ that is nonzero on the diagonal
pair $(A_y,B_y)$. On every off-diagonal pair with this suffix and on
$(A_*,B_y)$ it vanishes. The matrix with entries

$$p_y(u(A_x))-p_y(u(A_*))$$

is diagonal with all diagonal entries nonzero over K. Its rank is $2^k$.
Expanding each polynomial, the constant term cancels. Each nonconstant
monomial contributes an outer product of its evaluation differences and
its suffix coefficients. Their number bounds the rank by subadditivity.
On Boolean inputs one may replace repeated factors by a single factor.
This proves both bounds. This use of a matrix with prescribed zero pattern
is related to [de Wolf's nondeterministic rank](https://arxiv.org/abs/cs/0001014).

**Corollary for canonical UNSAT summaries.** Suppose a prefix vector is
combined with a suffix by a linear map in the prefix (for example, bilinear
multiplication), and there is one fixed representation $z$ for every UNSAT
result. If SAT results are distinguishable from it, subtract $z$ and apply
the first construction with $r=1$. This argument does not require an
efficient decoder. A noncanonical zero-test output already falls under A1
when its coordinates satisfy the stated degree bound.

## Repair attempt A2 — a real threshold

Suppose we instead take the sign of a real polynomial of degree at most r.
On the finite test family a single fixed convention for ties can be made
strict by adjusting each polynomial's constant slightly. The equality
family alone would be insufficient. For instance, the sign of
$1/2-(x-y)^2$ on integer codes tests equality with degree two.

Build prefixes and suffixes for $x,y\in\{0,1\}^k$ pinning disjoint pairs of
variables as above. The prefix also supplies fixed clauses computing the
AND of the first bit in pair i of x with the first bit in pair i of y, then
the running XOR of these products, with initial and final parity zero.
Each AND takes three clauses and each XOR four. A satisfying extension
exists exactly for even inner product. Lengths are again independent of
x and y. The sign matrix $H_{xy}=(-1)^{x\cdot y}$ satisfies
$H^T H=2^k I$ because flipping a coordinate on which two column labels
differ pairs off their contributions.

Expanding in prefix monomials gives a real matrix of rank at most
$\binom{d+r}{r}$ with this sign pattern. By
[Forster's sign-rank bound](https://doi.org/10.1016/S0022-0000(02)00019-3)
the rank is at least $2^{k/2}$. A derivation for this case follows.

Write $N=2^k$ and factor a real witness of rank $D<N$ as dot products
$a_i^T b_j$ in dimension D. Perturb the rows $a_i$ to make every D of
them independent, preserving the finitely many strict signs. Such choices
are dense because the product of the corresponding determinants is a
nonzero polynomial. Put $S=\sum_i e^{z_i} a_i a_i^T$ and minimize
$\log\det S$ on $\sum_i z_i=0$. By Cauchy–Binet the determinant is a
sum over D-subsets of positive squared determinants times the exponential
of the corresponding subset sum. The sum of the D largest coordinates
is positive on the unit sphere in this hyperplane (D is strictly below N),
so by compactness it grows at least linearly with the norm. Thus a minimum
exists. At it all derivatives $e^{z_i}a_i^T S^{-1}a_i$ are equal and sum
to D by the trace identity.

Normalize $S^{-1/2}a_i$ and $S^{1/2}b_j$ to unit vectors $v_i,w_j$.
The signs are unchanged and $\sum_i v_i v_i^T=(N/D)I$ by the derivative
identity. The sum of squared dot products is $N^2/D$, bounded above by
the sum of absolute dot products. The latter equals
$\sum_j w_j^T\sum_i H_{ij}v_i$, at most $N\sqrt N$ by Cauchy–Schwarz,
unit norms and orthogonality of H. Hence $D\ge\sqrt N$. The omitted
case $D\ge N$ already satisfies this inequality.

## Scope and reproduction

These are dimension and degree tradeoffs. Even arbitrary precision in each
coordinate would not help the stated low-degree tests. Actual computation
would also have to pay for coefficient construction, bit lengths and every
field operation. An explicit dense vector with exponentially many entries
cannot be filled in linear time on the target RAM. A compressed description
of such a vector may behave differently. Re-reading A, adaptive comparisons,
indirect loads, changing the split, high degree, and implicit representations
fall outside the argument when they violate the model. Even the Hadamard
family has a direct small algorithm using the two lists of pinned bits.

Run `python rank.py` in this directory (CPython 3.12.16, no dependencies,
no random seed and no `-O`). [Recorded output](rank.txt) covers k from 2 to 6
for the first two families and 1 to 4 for the last. The checker applies units,
exhausts the remaining assignments until it finds a witness or runs out, and
checks all pairs against the stated relation. It also checks all baseline
suffixes, the ASCII lengths, and row orthogonality in the threshold case.
It computes a few exact integer dimension bounds at k = 64. Big integer
binomial arithmetic here is for testing the inequality only.
