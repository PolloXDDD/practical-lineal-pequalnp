# Exact minimum loss from reachable Walsh signs

[Python](solver.py) · [C++17](solver.cpp) · [Lean sensitivity and lifting](../../formal/WalshLoss.lean) ·
[paired tests](tests.txt) · [benchmarks](bench.csv) · [source review](sources.md)

**Result.** A deterministic first pass computes the exact minimum number
of violated clauses when its local representation stays within fixed
limits. This happens on classes of unbounded treewidth, including the
two explicit families below. With those limits, even an unsuccessful
attempt takes O(n) time and O(n) words on the [binary RAM](../word/MODEL.md).
An exact continuation decides all other formulas. Its cost can dominate.
The general pass has no 2n+10 instruction guarantee.

The motivating observation from modular Hadamard constructions is to
preserve the action on the states the surrounding problem can actually
supply. Here the relevant signs form the image of a linear map over
the two-element field. A separate bound controls how far each signed
quantity may move. It licenses a modular computation even when the total
number of false clauses is much greater than the modulus.

## 1. The loss spectrum

For an assignment a let E(a) be the number of false clauses. A minimum
of zero is equivalent to SAT. Remove tautologies and duplicates of a
literal inside a clause, preserving this integer function. An empty
clause adds one. The implementation can transfer to the continuation
upon encountering a fourth distinct literal even if a later one would
make the clause tautological. It accepts all widths up to three.

For a set S let χ_S(a) = (−1) raised to the parity of a on S. Products
of characters correspond to symmetric difference of sets. Let c have
k ≤ 3 variables and let z be its unique falsifying assignment on them.
Its contribution to 8E is

    2^(3−k) ∏_{v in c} (1 + (−1)^z_v χ_{v})
      = 2^(3−k) Σ_{S ⊆ variables(c)} χ_S(z) χ_S(a).

The product is zero if a and z differ in any coordinate and is 2^k
otherwise. A negative literal makes its falsifying bit one. This is
the loss version of the sparse MAXSAT decomposition of Rana, Heckendorn
and Whitley (1998). It costs at most eight terms per input clause here.

After earlier variables have been minimized, maintain F = eight times
the minimum loss over them, as a function of the remaining variables.
Keep its constant coefficient exactly and the nonconstant coefficients
modulo M. The inductive invariant also requires that the underlying
coefficients be integers with supports of size at most three. At a
pivot x, separate the terms containing x.

    F(x,y) = A(y) + (−1)^x B(y)
    min_x F(x,y) = A(y) − |B(y)|.

Consequently the next step removes the terms containing x and adds the
spectrum of −|B|. This uses the values of B for the *same* y in both
cofactors. The new A need never be evaluated on the full cube.

## 2. How to use modulus 128 without losing a zero

Let p and q count the original retained clauses containing respectively
x and its negation, one per clause. At fixed y write u and v for the
minimum unscaled losses at x=0 and x=1. If the assignment of the earlier
variables minimizing v is used at x=0, at most p more clauses can fail.
Reverse this comparison using the minimizer of u. Thus

    −q ≤ u−v ≤ p,       B = 4(u−v).

This estimate survives **any number of earlier eliminations**, irrespective
of the new intermediate degrees. The proof works for any nonempty common
set of earlier assignments. [WalshLoss.lean](../../formal/WalshLoss.lean)
derives both bounds from ordinary CNF semantics and proves the following
lift through equality of residue classes.

Choose M as the least power of two at least 128 strictly greater than
4 times the maximum original p+q. For any residue R of B, recover

    B = ((R + 4q) mod M) − 4q.

Indeed 0 ≤ B+4q ≤ 4(p+q) < M. For p+q ≤ 31 this works at M=128.
A variable of degree 32 can require the next modulus. With 32 copies
of (x OR y), the two settings of y yield B=128 and B=0 with the same
residue and different absolute values. The code increases M to 256.
The test exhausts all 11,440 signed differences allowed by every pair
p,q with p+q ≤ 31. The theorem concerns a bounded derivative. A residue
of the total number of models can be zero on a satisfiable instance.

**Why zero coefficients can be dropped.** Each true coefficient of B
is an average of B multiplied by a sign. Its absolute value is at most
4 max(p,q) < M. Its vanishing residue therefore certifies actual zero.
This fact is needed before computing the sign patterns in the next step.
The constant of F may be much larger than M and is never reduced.

## 3. Reachable contexts and the second transform

Combine equal tails T after removing x from the incident characters.
Let T₀ be the first surviving tail. If no tail survives, B is zero.
Otherwise form the binary linear span V of the differences T Δ T₀.
The list starts with the empty set. Whenever a new difference is absent,
append the symmetric difference of each old member with the new vector.
This doubles the list, creates no collisions, and records coordinates
relative to an independent basis. Write r for its rank and h=2^r.

For each y let t be the r-bit vector of parities on this basis.
Every t occurs because independent linear functionals are jointly
surjective. The difference signs of all terms are fixed by t. If T₀
belongs to V, its sign is also fixed and must be applied **before** the
asymmetric lift. Otherwise the basis extends by T₀, so each t admits a
representative of positive base sign. All other representatives at the
same t flip B as a whole and leave its magnitude unchanged. Only h
evaluations are needed, even if many different variables occur.

Writing d(T) for the basis coordinates of T Δ T₀, the first transform
sums the coefficient at T times (−1)^(d(T)·t). Account for the base
sign, lift the result and take its absolute value H(t). Transform H
again over the integers. For frequency j, divide the resulting sum by
h and negate it. Attach the answer to the set whose coordinates are j.
The inverse follows by pairing t with t plus one unit vector whenever
two characters differ. Equal characters have inner product h. This
division is exact on accepted paths. No inverse of two modulo 128 is
used. In particular, division of an arbitrary modular transform by its
even order would be unjustified.

Re-expand only nonzero terms. An output of width above three or a
nonintegral coefficient causes a transfer to the complete solver.
This is a representation decision, never an answer to SAT. Once all
variables have been eliminated, the remaining constant is exactly
eight times the minimum loss. Testing it for zero proves both outcomes.

## 4. Termination, representation cost and paired implementations

The input is the [binary stream](../word/MODEL.md) with all payload
bytes included. The continuation and the initial renaming use the
[charged bit trie](../word/README.md#general-continuation). Even a huge
name is treated as 32-bit chunks. First occurrence gives the dense order
for ties. Use a counting sort by original degree, with at most m+1
buckets for m retained clauses. Orient each nonconstant term to the first
remaining variable in that order. No global hash table is needed.

* A pivot streams its bucket once. At most 16 different nonzero keys are
  held simultaneously. Equal tails merge immediately and zero residues
  release their slots. A seventeenth live key causes transfer. The order
  includes all records before merging, so cancellation time is charged.
* The rank test stops on a fifth independent difference. Thus h ≤ 16.
  Each input tail has at most two indices, a difference at most four and
  a span entry at most 16. The temporary arrays have constant dimensions.
  Python uses two butterfly transforms with at most 32 pairs each. C++
  independently evaluates at most 256 products of signs and values per
  transform using the same basis order.
* Each of k pivot variables is visited once. Each emits at most 16
  terms. Thus initial and new terms number at most 8m+16k. Each is
  read at most once after insertion. Loop counts for bounded arrays
  and sorting a three-element mask are constant. Order, bucket, degree
  and trie initialization are linear. A flat linked pool suffices for
  records. The host dynamic arrays use geometric growth, with total
  copying proportional to entries appended. Clearing and releasing the
  arrays is also charged.
* M ≤ max(128,8m). Modulo a power of two means a low-bit mask. Doubling
  the common modulus costs O(log(m+2)) steps **in total**. The first
  integer transform has magnitude below 16M, the second at most 64m.
  The exact constant stays between 0 and 8m at pivot boundaries.
  These quantities and loop indices fit a fixed number of ordinary
  RAM words. Use unsigned magnitudes with a sign bit, or two's complement
  with explicit sign handling. Division by h is a shift after checking
  divisibility. No unit-cost general division, dense matrix operation or
  unbounded integer primitive is required.

Together these give deterministic O(n) time for the attempted pass and
O(n) work words, O(n log(n+2)) bits. The constants include 32 trie levels
per word and up to 16-way comparisons. They do not establish the target
coefficient two. Only the **compiled special case** has a separate
instruction proof. On any transfer the current state is discarded and
the original valid bytes are given to the finite [word search](../word/README.md).
Its worst-case contribution is exponential in k. The whole procedure
terminates on all inputs. Both kernels implement the invariants above.
In C++ an additional guard transfers for host lengths beyond the safe
range of bounded 64-bit arithmetic. Finite hosts are subject to memory
limits. Python runtime, C++ runtime and the RAM proof are distinct.

## 5. Why the width of the input graph can grow

[Generators](families.py) use four ordinary clauses per ternary parity
relation, one for each excluded tuple. Exactly one of those clauses
fails on a parity violation. For one private w, shared p and endpoints
u,v, use two relations

    w ⊕ u ⊕ p = a,           w ⊕ v ⊕ p = b.

For fixed outside bits, minimizing over w contributes exactly the
indicator of u ⊕ v ≠ a ⊕ b. The two constraints either agree about w
or one must fail. In the spectrum the shared p drops out of the
difference of the two tails. This needs only two reachable signs.
The resulting cycle has minimum zero if the link labels XOR to zero.
Otherwise at least one link fails and a chain assignment violates
exactly one. With equal multiplicity t per link the optimum is 0 or t.

* **Grid.** Use a cycle of g=m² endpoints, one private variable per
  link and p_i=z_(i+m mod g). Contract each private vertex to its first
  endpoint. The primal graph then contains the horizontal and vertical
  edges of an m-by-m grid. Every private name has degree eight in the
  clause list and each endpoint has degree 16. Modulus 128 suffices.
* **Clique.** For k≥3 endpoints, take a separate private variable for
  every link and every choice of p distinct from the two endpoints.
  The endpoints form a k-clique already in the primal graph. Each
  endpoint occurs 16(k−2) times. The minimum on the odd cycle of labels
  is k−2, so these examples also test non-Boolean costs.

All private variables come first by degree. For each private variable
the two four-clause groups cancel their lower-order terms. For a fixed
endpoint bucket, terms originally oriented there cancel within each
consecutive four-clause group, since the surviving ternary character is
oriented to w. Such a group uses at most four local keys. All terms from
eliminating w are appended after the original groups. These aggregate
onto the two neighboring cycle edges. Every later elimination on the
cycle preserves a graph of maximum degree two, as minimizing a vertex
with two parity penalties adds at most one parity penalty between its
neighbors and a constant. Parallel edges first combine, and an isolated
vertex vanishes. Thus the limit of 16 simultaneous keys is respected,
the difference rank is at most one, all coefficients remain integral
at scale eight, and these families **always finish in the linear pass**.
This is a sufficient class even without telling the algorithm its links.

## 6. Tests and replication

Run from the root with Python 3.12, GCC 14 and Lean 4.36.0 on PATH.

~~~sh
python3 formal/check.py
python3 -m research.walsh.check --quick --sanitize | diff -u research/walsh/sanitize.txt -
python3 -m research.walsh.check | diff -u research/walsh/tests.txt -
python3 -m research.walsh.bench | diff -u research/walsh/bench.csv -
python3 -m research.walsh.bench --timing 3
python3 -m research.walsh.solver < instance.bin
g++ -O3 -std=c++17 research/walsh/solver.cpp -o /tmp/walsh
/tmp/walsh < instance.bin
~~~

The [full test](check.py) compared Python and C++ decisions, exit
reasons, minima and counters against exhaustive assignments for 36,760
valid records. It includes every ordered stream on names 1–6 through
five words, a seeded set of random and sparse inputs, signed occurrence
boundaries, two small graph families and capacity controls. It checked
all 354,689 reported intermediate states against independent conditional
minima, including the exact mean and the residue at each tested row.
The projection computed 30,223 optima. The continuation handled the rest.
Twelve malformed adapter cases were rejected. [Timings](timings.csv) are
medians of three runs on an Intel Xeon Platinum 8573C with Python 3.12.14
and g++ 14.2.0. Python times include the solver call. C++ times include
process launch, byte transfer, validation and diagnostics. Wall times
vary with load. [Deterministic records](bench.csv) retain the input hashes
and structural counters separately.
