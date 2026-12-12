# Adaptive queries on both sides of a SAT split

**Status** · A restricted tree lower bound, a matching family of test
instances, and a deterministic way around that bound for one recognizable
class. This is a mathematical argument with reproducible finite checks.
There is no claim of priority, Lean verification or a lower bound for
general SAT. Use the [repository encoding and machine](../../MODEL.md).

## What was tried

The [earlier obstruction](../structure/affine-covers.md) permits separate
summaries of the two sets of private gates. Allow joint reasoning instead.
An algorithm can derive polynomial consequences of all the clauses, query
an arbitrary parity of the variables including private wires, and repeat
on each outcome. Can very low degree suffice, with few branches, once
the two lists of gates can interact?

**Result.** For arbitrarily large $N$ there are unsatisfiable width-three
CNFs of $n=Θ(N\log N)$ bytes such that every binary tree of the following
kind has at least

$$
2^{(\lfloor N/12\rfloor-d)/t}
$$

leaves. Assume $t\ge1$ and $d\ge\max(3,t)$. Each query can be any Boolean
polynomial of degree at most $t$ over the binary field in all the formula
variables, chosen adaptively. Each leaf proves conflict by polynomial
calculus over that field with degree at most $d$ using the entire formula
and the equations along its path. There is no limit on the number of
polynomial lines per leaf. Parities have $t=1$. More generally every
predicate on at most $t$ bits fits. For constant $d,t$ the count is
$2^{Ω(n/\log n)}$.

This measures leaves that must be represented or visited explicitly.
Sharing or summarizing across branches may invalidate an inference from
leaf count to runtime. Other fields, auxiliary global operations, learned
lemmas of unrestricted derivation degree, and other algorithms lie outside
the result. In particular, [recognize.py](recognize.py) solves the very
same construction in linear time after parsing.

For the finite $N=480$ instance below, parity trees with $d=3$ need at
least **137,438,953,472 leaves**, compared with a budget of **23,638,208**
instructions. The count alone excludes a strategy that visits each such
leaf and spends at least one instruction per visit.

## The calculus and a tree argument

Work in the Boolean ring $\mathbb F_2[x_1,\ldots,x_k]/(x_i^2-x_i)_i$.
A line $p$ means $p=0$. Allow the zero line, the premises, sums, and
multiplication of a previously derived line by a variable. Measure degree
*after* multilinearization. The initial line of a clause is the product of
$1+\ell$ over its literals, where a negative literal is $1+x_i$. A
refutation derives $1$. A query $f$ with answer $b$ adds $f+b$.

**Lemma.** A tree as above with $L$ leaves yields a single refutation
of degree at most $d+t\lfloor\log_2 L\rfloor$.

At a node, inductively refute the child with fewer leaves, breaking ties
arbitrarily. If its extra equation is $q=0$, multiply each line of that
proof by $1+q$. The child equation becomes zero since $q^2=q$. Other
premises can be multiplied term by term using at most $t$ extra degrees.
Addition and multiplication by a variable commute with this
transformation. The latter produces the multilinear product of $1+q$
with the original result, so degree after reduction rises by at most $t$
even if that original multiplication dropped degree. The last line now
gives $1+q$, exactly the other child's assumption. Append that child's
proof unchanged. Only the smaller subtree, with at most $L/2$ leaves,
pays the $t$ extra degrees. The base case is the given leaf refutation.

## A Boolean encoding of flow modulo three

Take a connected loopless undirected multigraph with $N$ vertices, $m$
edges and fixed orientations. Give vertex $v$ a charge $b_v$ modulo
three. Edge labels are $Y_e$ in the multiplicative group of

$$
\mathbb F_4=\mathbb F_2[ω]/(ω^2+ω+1).
$$

Use two Boolean bits $a,b$ per edge for $a+bω$ and require $a\lor b$.
The labels $1,ω,ω^2$ then correspond exactly to the three residues.
A vertex requires

$$
P_v=\prod_{e\text{ out of }v}Y_e
    \prod_{e\text{ into }v}Y_e^{-1}=ω^{b_v}.
$$

Each inverse is the pair $(a+b,b)$ since inversion is squaring. To
multiply $(a,b)$ and $(c,d)$ use $p=ac$, $q=bd$, $r=(a+b)(c+d)$
and output $(p+q,p+r)$. This uses three AND and four XOR gates. Multiply
the incident labels in sequence, then assert both output bits by units.
Use the full gate equivalences in [cnf.py](cnf.py). Every setting of the
edge bits uniquely determines all gates.

There are $m$ inverse gates and $2m-N$ multiplications. This gives
$17m-7N$ variables, $55m-23N$ clauses and $152m-67N$ literal occurrences.
The family below has $N\le m\le22N$, bounded occurrence counts and
dense numeric identifiers. All variables occur, hence the byte bound.

The equations are inconsistent if $\sum b_v\ne0$ since multiplying them
cancels every edge. Conversely, if the sum vanishes, set non-tree edge
exponents to zero. Strip leaves of a spanning tree, fixing the incident
tree edge to satisfy the leaf and adding the leaf's residual charge to
its parent. At the root the residual is the sum. This also works per
component of a disconnected graph. The result gives a witness on the
positive instances.

## Graph condition

Require that after deleting at most $N/6$ vertices a component of size
strictly greater than $2N/3$ remains. If this fails, one can group the
remaining components into two sets $S,T$ with no edge between them,
$N/3\le |S|\le2N/3$ and $|T|\ge N/6$. Indeed take a component already
in that interval or accumulate smaller ones until first reaching $N/3$.

For existence use a cycle and 21 independent uniform permutations, each
contributing an edge from each vertex to its image. Ignore loops and
keep parallel edges. For fixed disjoint $S,T$ as above, the chance that
all images of $S$ avoid $T$ is at most $(5/6)^{21|S|}$ by sampling
without replacement. The union bound over at most $3^N$ pairs is at most
$[3(5/6)^7]^N<1$. Thus a graph of maximum degree at most 44 exists.
The next argument only needs the deletion condition and connectedness.

## Degree lower bound by local consistency of monomials

Fix charges of nonzero sum. Suppose there is a refutation of degree $D$
with $D+1\le N/12$. We may take $D\ge3$ when applying the tree lemma.
Put $R=D+1$. Substitute into every Boolean wire its value as a function
of **unconstrained nonzero** labels. In particular
$b=Y+Y^2$ and $a=ω^2Y+ω Y^2$. Every gate is evaluated by its defining
function. Substitution respects all ring operations since these values
are Boolean.

Use the basis $Y^u=\prod_e Y_e^{u_e}$, with $u\in(\mathbb Z/3)^m$, for
functions on the label space with values in $\mathbb F_4$. The exponents
add modulo three. Independence follows by interpolating one variable at
a time using the three distinct nonzero points and degree at most two.
Every wire is a function of edges incident to one vertex. Thus every
monomial of its expansion has support covered by the star of one vertex.
A product of $j$ wires uses only monomials covered by $j$ stars.

Consider all exponent vectors whose supports are covered by at most
$R$ stars. Define $(\delta z)_{i\to j}=z_i-z_j$ for vertex vectors $z$
modulo three. Group the considered exponents by cosets of the image of
$\delta$. For two in a common class, $u-v=\delta z$. The potential $z$
is unique up to an additive constant by connectedness. Outside a union
of at most $2R\le N/6$ star centers, all remaining edges have zero
difference. Thus $z$ is constant on a component of more than $2N/3$
vertices. Normalize by shifting that value to zero. The resulting
$z(u,v)$ is uniquely characterized by the difference and by having
fewer than $N/3$ nonzero entries.

For $u,v,w$ in one class, the three normalized potentials for $(u,v)$,
$(v,w)$ and $(u,w)$ vanish simultaneously somewhere since their
combined supports have size less than $N$. Hence

$$
z(u,v)+z(v,w)=z(u,w).
$$

The two sides differ by a constant and agree at that vertex.
In each class choose a representative $h$ from the considered set.
Define a linear map $M$ from the considered monomial span to a vector
space with independent basis elements $E_{[h]}$ by

$$
M(Y^u)=ω^{\sum_i b_i z(u,h)_i} E_{[h]}.
$$

Two monomials in the same class have image ratio
$ω^{\sum_i b_i z(u,v)_i}$. This ratio is unchanged by translating both
exponents by any common vector, provided they stay within the considered
set. Their difference and its unique normalization are unchanged.

All input lines map to zero after substitution. Gate clauses and the
nonzero tests vanish as functions of the labels. The output units are
linear combinations over $\mathbb F_4$ of $1,P_v,P_v^2$. For $j=1,2$
the exponent of $P_v^j$ is $\delta(j e_v)$, where $e_v$ is a vertex
basis vector. Its normalized potential relative to zero is $j e_v$.
The map therefore replaces $P_v^j$ by $ω^{j b_v}$ times the image of
$1$, satisfying the units.

A degree-$D$ line has support covered **term by term** by at most $D$
stars. If its image is zero, terms in each class cancel with the stated
ratios. Multiplying by a single monomial from a wire translates all the
terms, using at most $D+1=R$ stars per term. The same cancellations hold
by the translation property. By linearity they hold upon multiplying by
the entire wire. This proves preservation under every rule, including
multiplication followed by degree reduction. Yet $M(1)\ne0$. This is
the desired contradiction. In particular a refutation must have degree
at least $\lfloor N/12\rfloor$ for the application above. Combining
with the tree lemma gives the advertised leaf count.

This proof uses the incompatible characteristics underlying
[Buss, Grigoriev, Impagliazzo and Pitassi](https://doi.org/10.1006/jcss.2000.1726).
The arguments here specify the wire encoding, a vertex-star invariant,
tree conversion and constants for this experiment.

## A reproducible finite certificate

From the repository root with CPython 3.12.14, run without optimization.

```sh
python3 -m research.joint.check_flow
mkdir -p build
python3 -m research.joint.flow 480 --rounds 21 --seed 17 > build/flow-unsat.cnf
python3 -m research.joint.flow 480 --rounds 21 --seed 17 --sat > build/flow-sat.cnf
```

The
[recorded output](check_flow.txt) gives hashes, byte lengths and exact
test counts. There are 10,538 edges and 568,550 clauses for each large
instance. The tests also exhaust all assignments of primary bits, and
all assignments including auxiliary wires when there are at most 14
variables, on the explicit small graph and charge families in
[check_flow.py](check_flow.py). Gate tables include repeated and negated
wires. The mutation check replaces each literal individually in a
13-variable example by each other signed identifier, with exhaustive
rechecking on every accepted mutation.

For the large graph form the symmetric adjacency matrix $A$ with loops
restored as diagonal weights so every row sums to 44. The exact integers
are

$$
\operatorname{tr}(A^{16})-44^{16}
=9\,349\,218\,275\,202\,837\,804
<3\,011\,361\,496\,339\,065\,143\,296=22^{16}.
$$

The largest absolute eigenvalue on the space orthogonal to the constant
vector is therefore less than 22. For any set of fraction $a$, subtract
its mean from the indicator and apply $44I-A$ to get at least
$22Na(1-a)$ crossing edges, counting multiplicity. In the failed
deletion scenario above, the fractions for $S,T$ give a combined lower
bound of $22N(2/9+5/36)>44N/6$ crossing edges. All would be incident to
the deleted vertices, whose total degree is at most $44N/6$.

The trace checker packs matrix rows in integers with radix strictly
greater than $44^{16}$. It repeatedly sums neighboring rows, starting
from the identity. Every entry through step 16 is bounded by the row
sum, so there is no carry. These large integer operations are solely
for checking a finite graph. They cost time and space proportional to
their actual bit lengths per addition and give the SAT solver no free
arithmetic.

## An escape through the recognized representation

After [parsing and dense renaming](../../reference/dimacs.py),
[recognize.py](recognize.py) checks the exact edge and product blocks.
The first $m$ edges introduce triples of fresh identifiers for $a,b,a+b$.
The parser's ordering makes every identifier in a valid block predictable.
Each product must be the specified seven gates, start at two incident
labels or continue the previous accumulator, and end in two nonzero-code
units per vertex. A vertex of degree one directly asserts an incident
label. Every edge must occur once with each orientation at distinct
vertices. This validates a full decoding to a graph and charges. It
suffices that the order within a vertex is some permutation of its
incidences. Multiplication commutes. Declining an unrecognized input
returns `None` and requires a complete fallback.

All checks use bounded-size blocks with constant-size comparisons of
word-sized identifiers. The degree-one and degree-higher cases consume
at least two clauses per vertex. The graph traversal uses adjacency
lists, one visit to each incidence, an explicit stack and a reverse
tree-edge list. Charges and labels stay in a constant range. With arrays
reserved by counting the input, these operations take $O(n)$ scalar RAM
instructions and $O(n)$ words, with no claim of a small constant.
Python objects and its dynamic lists have separate runtime overheads.
This succeeds on these two outcomes by changing the method. It gives
no bound for the required fallback.
