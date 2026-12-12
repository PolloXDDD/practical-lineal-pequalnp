# Counting through parity constraints

**Status · 2026-12-12.** Written arguments, executable Python and C++20
implementations and finite differential tests. No Lean verification of
this line, general polynomial bound or priority claim.

[The obstruction](obstruction.md) proves a representation lower bound
on a family of minimally unsatisfiable width-three CNFs. Even after
deleting one clause, every cover of all models by supports of explicit
tree tensors has exponentially large total width in the family parameter.
Each tensor can choose its own field, binary tree, invertible affine
Boolean coordinates and nonzero weights. The proof allows overlap and
requires exact union. Cancellations outside the target support and direct
computation of a scalar are outside this model.

Here we use such cancellation. On that family, arbitrary deletion of
$d$ clauses permits exact model counting in
$2^{1+4d} \operatorname{poly}(n)$ time, including after permutation of
clauses, literals, variable names and independent polarity changes of the
variables. For $d=1$ this gives a polynomial count on the same formulas
whose model sets are hard to represent. It also works for $d=O(\log n)$.
This is a property of the inputs. The solver gets no gate labels,
permutation, deletion list, expected count or code parameters.

## Commands and meaning

From the repository root run the following with Python 3 and a C++20 compiler.

```sh
mkdir -p research/global/build
c++ -std=c++20 -O2 research/global/gauss.cpp -o research/global/build/gauss
python3 research/global/family.py --length 10 --omit 11 > research/global/build/example.cnf
python3 -m research.global.gauss --stats < research/global/build/example.cnf
research/global/build/gauss --stats < research/global/build/example.cnf
```

Both print `SAT 277 28 3 39 1 gauss 0x200`. Without `--stats` they print
just the decision. Extra fields give the number of parity rows, AND
equations, residual clauses, free variables after parity elimination,
dimension of the surviving masks, method and hexadecimal model count.
A contradictory parity system uses `conflict` with both dimensions
reported as zero. The counter counts assignments on **all occurring
names**, including names only seen in tautologies, before simplification.
Unused declared names do not affect the decision. This avoids having
to emit enormous numbers when the header is much larger than the formula.
The two parsers are [the shared readers](../../reference) for
[the fixed ASCII encoding](../../MODEL.md). Generation uses separate
exponential finite searches to certify the example parameters. No such
search is part of the solver.

## Algorithm and proof

Use $\mathbb F_2$ for bits. Signed literal $-i$ is the affine expression
$1+x_i$. Arithmetic on counts and signs is ordinary exact integer arithmetic.

### 1. Extract disjoint constraints

Delete tautological clauses and repeated literals and clauses. A normalized
clause on distinct names excludes exactly one bit pattern, with a one
at each negative literal. For each support of width one through three,
group clauses by the parity of this pattern. A group of size $2^{w-1}$
excludes exactly that whole parity class. Replace it by the opposite
parity equation. An empty clause becomes $0=1$. Next find a ternary
$(-a,-b,z)$ accompanied by $(a,-z)$ and $(b,-z)$, with signed literals.
These three clauses together are exactly $z=ab$. Remove them and keep
the equation. Try candidates in lexicographic order after sorting
each clause by absolute identifier and try $z$ in that internal order.
Every time a binary is used, remove it. Leave all unrecognized clauses
unchanged. The resulting constraints are equivalent on all assignments.
No acyclicity, unique gate decomposition or direction of computation is
required.

Write $Ax=b$ for the parity system on $v$ compressed names and let
$D=v-\operatorname{rank}A$. If inconsistent, return zero. Otherwise
there are $2^D$ assignments before testing the $g$ AND equations
$q_j(x)=z_j+a_jb_j=0$ and the residual clauses. Group the residuals by
support, with group sizes $c_i$. Distinct false patterns in each group
are disjoint, so the group indicator is one minus the sum of the false
pattern indicators. Expand this product by selecting no clause or one
clause per group. For each selection $S$ impose the chosen false patterns
as additional affine constraints to obtain a space $L_S$, possibly empty.
Its sign is $(-1)^{|S|}$.

### 2. Eliminate redundant sums before enumeration

For each mask $u\in\mathbb F_2^g$ define $Q_u=\sum_j u_j q_j$.
The indicator of $q(x)=0$ is $2^{-g}\sum_u(-1)^{Q_u(x)}$ by factoring
the sum into $g$ binary sums. Let $B$ consist of the coefficient rows
of $A$, the coordinate rows of all AND **inputs** and the coordinate
rows of every residual variable. Let $Z$ have one coordinate row per
AND **output**. These are directions only, so ignore offsets and signs.

For every $w\in\ker B$, translation by $w$ permutes $L_S$ and changes
$Q_u$ by $u^T Z w$. If this bit can equal one, the sum over $L_S$ is
zero. All contributions therefore come from

$$
U=\{u:u^T Z\in\operatorname{rowspan} B\},\qquad
h=\dim U=g+\operatorname{rank} B-
              \operatorname{rank}\begin{pmatrix} B \\ Z\end{pmatrix}.
$$

Equivalently $h=g-\dim Z(\ker B)$. To find a basis, insert $B$ into
a binary echelon system with zero tags. Insert each $Z_j$ with the
$j$th unit tag, XORing tags on every elimination. A dependency yields
a tag in $U$ with a fresh last nonzero coordinate. These tags are
independent, and their number is $h$ by the rank formula. Thus count

$$
N=2^{-g}\sum_S(-1)^{|S|}\sum_{u\in U}
      \sum_{x\in L_S}(-1)^{Q_u(x)}.
$$

The denominator remains $2^g$, including when every nonzero mask
cancels. In particular, a nonempty affine system with $h=0$ and no
residuals has exactly $2^{D-g}$ solutions.

### 3. Compute each signed sum

For nonempty $L_S$, solve the pivot equations in increasing order of
their highest coefficient to express all names as affine functions
of its $D_S$ free bits. Every free assignment extends uniquely.
Substitute into $Q_u$, using $x_i^2=x_i$. For a quadratic term $xy$,
write the polynomial as $xy+xa+yb+r$, where $a,b$ are affine in the
remaining bits and $r$ omits $x,y$. Summing out $x$ yields zero except
when $y=a$, and then summing out $y$ gives $2(-1)^{ab+r}$. Each step
removes two variables and preserves degree at most two. An isolated bit
with nonzero linear coefficient cancels the entire sum. Each other isolated
bit contributes a factor two. With $j$ pairs eliminated, a nonzero
result is $\pm 2^{D_S-j}$ with sign given by the final constant.
The zero mask contributes $2^{D_S}$ directly.

The alternative `direct` path enumerates the $2^D$ free assignments and
tests all gates and residual clauses. It is selected when
$D<H=h+\sum_i\lceil\log_2(c_i+1)\rceil$. Both paths return exactly $N$.
Loops are bounded by finite sets or eliminate a variable or pivot each
iteration. This proves termination and both directions of the SAT
decision $N>0$, including the empty conjunction.

### 4. Cost and scope

There are at most $2^{\min(D,H)}$ free assignments or signed sums.
Every exponent is $O(n)$ for $n$ bytes. Each dense array has $O(n)$
rows of $O(n)$ bits. Echelon operations, forming quadratic terms and
eliminating pairs take polynomial time per sum. For example, the dense
algebra uses at most $O(n^3)$ bit visits with indexed rows in an ordinary
bit-array implementation. Allowing a further polynomial factor for
copying and indexing Python integers or for worst-case set and sorting
operations still gives $2^{\min(D,H)}\operatorname{poly}(n)$ time.
The absolute sum before division is bounded by $2^{v+g+\sum_i c_i}$.
Python uses exact integers and C++ accumulates positive and negative
powers of two separately with binary carries. Masks, iteration and
accumulation charge for multiword values. No machine-sized power of
two is needed for the iteration count.

The [Python](gauss.py) and [C++](gauss.cpp) implementations use
$O(n^2)$ bits plus $O(n)$ indexing words on conventional hosts.
This exceeds the linear address budget of [MODEL.md](../../MODEL.md)
in general. The time bound here concerns the dense algorithm with
sufficient storage. No exact instruction count, linear space for
these dense implementations or improvement on the scalar lower bound
is inferred.

## Why the obstruction family needs few masks

Use the construction in [section 4 of the proof](obstruction.md).
All original parity blocks have distinct supports, as each XOR has
a fresh output, a row equality either has a private wire or is a
distinct weight-two check, and the final inequality has its own pair.
Each AND has two distinct input wires and a fresh $y$ used elsewhere
only in the accumulator. Its two binary supports are distinct from all
other binary supports. No parity triple contains both $y$ and an AND
input. Thus after any deletions, the recognizer still takes every
undamaged block and cannot steal pieces from other blocks. In detail,
a broken parity triple cannot use a surviving parity binary as an
AND input-output pair together with another binary. An inner row
triple contains at most two raw sites. Its private wires only appear
in an equality with the row's **last** site, absent from the triple.
Input and accumulation triples have at most one terminal binary pair
inside their support and no pair containing $y$ and its generating
AND input. A surviving partial AND has no replacement binary. These
facts are invariant under renaming, reordering and signed flips.

Every damaged parity gate leaves at most three residual clauses with a
single support, costing at most two in $H-h$. A damaged AND leaves at
most two clauses, costing at most two. Combining groups could only
decrease this bound. Consequently $H-h\le 2d$.

For the undamaged construction, consider homogeneous translations
holding raw inputs, guards and all AND inputs fixed. Allow the $2M$
AND outputs to vary freely subject to their total parity being zero,
and propagate the induced changes through the accumulation XORs. These
translations preserve all parity rows, including the final output
relation. Their image on the $2M$ outputs has dimension $2M-1$.
This argument concerns the *linear parts* of the equations, even
when their affine offsets conflict after imposing the products.

After damage, also require every residual coordinate to be fixed.
Each damaged parity block costs at most two dimensions because its
original homogeneous equation still holds on these translations.
A damaged AND costs at most one because its inputs are already fixed.
Projecting away each no-longer-recognized output costs at most one
more. Hence with $g$ surviving products,

$$
\dim Z(\ker B)\ \ge\ (2M-1)-2d-(2M-g)=g-1-2d.
$$

Coordinates that disappeared entirely from the encoding can simply
be dropped from these translations. Thus $h\le 1+2d$ and $H\le 1+4d$.
The construction's code distance and graph estimates play no role
in this upper bound. A one-clause deletion admits at most 32 signed
sums, regardless of the code parameter.

## Explicit exponential case on both outcomes

For $q\ge 2$ take disjoint triples $(t_i,x_i,z_i)$ and impose
$z_i=t_ix_i$ and $z_i=1+x_i$ on each. Equate consecutive $t_i$.
Finally require $x_1=x_2$ for the SAT case or $x_1\ne x_2$ for UNSAT.
Each product forces $x_i=1$ and $t_i=z_i=0$. Thus the SAT version has
one model. These connected bounded-occurrence formulas use $3q$ names
and $\Theta(q\log q)$ bytes. They have no unit or residual clauses.
Parity extraction consumes the two equal-sign binaries on $(x_i,z_i)$,
leaving the AND binary intact. There are $2q$ independent parity rows
and $D=q$. Every output row lies in the span of its input row and the
corresponding parity row. Consequently $h=H=q$. At the tie the solver
uses `gauss` and visits all $2^q$ masks on both outcomes. This is a
lower bound on this algorithm only. Local reasoning already solves
the example. See `ladder` in [the test generator](check_solver.py).

## Reproduction and limits

Recorded on x86-64 Linux with CPython 3.12.14 and GCC 14.2.0. From the
repository root run with assertions enabled and Bash `set -o pipefail`.

```sh
python3 research/global/check_obstruction.py | diff -u research/global/obstruction.txt -
python3 -m research.global.check_solver | diff -u research/global/solver.txt -
python3 -m research.global.check_solver --quick --sanitize | diff -u research/global/sanitize.txt -
```

* [The construction tests](check_obstruction.py) reproduce the rational
  estimates and the derivative count on small graphs. They check every
  invertible three-bit linear chart with weighted supports over two fields,
  inspect all assignments to 23- and 18-variable networks and exhaust all
  primary inputs and single-gate faults on a 316-variable network.
* [The solver checks](check_solver.py) cover all 2,198 multilinear binary
  quadratics in at most four variables and 450 further random product sums.
  Python and C++ match decisions, counts and structural statistics on
  24,756 CNFs. Small cases use independent complete truth assignments,
  including every subset of the unit and ternary clauses on three variables
  and separately every subset of the binaries. Other domains include
  arbitrary signed cyclic gates, sparse 5,000-digit names, cross-word
  counts, the ladder, every single deletion on the 316-variable network
  and 36 multiple deletions with an independent exhaustive input and
  fault oracle. Larger tests use the proved contradiction and final
  deletion count. Clause and literal orders and variable polarities
  are scrambled in the damaged and larger tests.
* [Full results](solver.txt) include SHA-256 of the concatenation of each
  decimal byte length and LF, encoded input and expected report with LF.
  [The quick run](sanitize.txt) enables AddressSanitizer and UBSan.
  Neither finite check proves the asymptotic theorem.

The method builds on elementary character orthogonality, binary linear
algebra, inclusion-exclusion and classical quadratic Gauss sums. The
restricted representation proof lists its own references. No exhaustive
prior-art comparison has been made.
