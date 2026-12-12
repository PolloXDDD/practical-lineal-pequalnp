# Deciding CNF by joint affine restrictions

[Python](solver.py) and [C++17](solver.hpp) work on all signed clauses
together over the binary field. A polynomial test finds a minimum-dimensional
restriction basis whenever its dimension equals a computable packing bound.
Otherwise the solver can search for a minimum or use at most twice the
minimum dimension directly. **Both modes decide SAT exactly.** The bounds
below concern this representation. They are written proofs with executable
checks. A Lean verification and the general 2n+10 goal remain open.

## Run and verify

From the repository root with the [shared DIMACS encoding](../../MODEL.md),

```sh
c++ -std=c++17 -O2 research/joint/solver.cpp -o /tmp/joint
python3 -m research.joint.families twins 64 | /tmp/joint --stats
python3 -m research.joint.families twins 64 --sat | python3 -m research.joint.solver --stats
python3 -m research.joint.check
python3 -m research.joint.check --sanitize
python3 -m research.joint.check_linear
```

Both programs accept `--approximate` for the larger basis and `--no-flow`
to disable the [flow shortcut](flow.md). Python also offers `--sparse`.
The statistics following SAT or UNSAT give, in order, flow recognition,
products, single-product consequences, pair consequences, packed planes,
cover search nodes, tightness tests, selected dimension and cells visited.

The [paired tests](check.py) compare both cover modes against independent
parsing and truth tables, including signed gate blocks with repeated inputs.
They sample sparse runs, compare every reported counter, exercise the flow
recognizer and check the [structured examples](families.py). The
[linear algebra tests](check_linear.py) enumerate spans and candidate
subspaces directly. [Solver output](check.txt) and [linear checks](check_linear.txt)
were reproduced with Python 3.12.14 and GCC 14.2.0. The sanitized C++ run
matched the regular run.

## Compiling and simplifying

The strict flow recognizer checks complete ordered gate patterns and incidence
constraints before using the component charge criterion. Unrecognized inputs
continue to the following general procedure.

An affine form has a constant bit and variable coefficients. A stored row f
means f = 0. A positive literal is its variable, a negative literal adds one.
Compile the [ordered gate blocks](cnf.py) exactly when they match. XOR gives
a row and AND gives a product equation uv = z, including for signed or repeated
literals. For every other clause require the product of the complemented
literals to vanish. The empty product is one. Units give rows, and longer
products use fresh partial-product variables. Every satisfying assignment
extends by computing those partial products, and every extension satisfying
the equations satisfies the original clauses.

Maintain the span of rows. A constant one in the span proves contradiction.
Otherwise reduce affine forms modulo these rows and constants, calling the
resulting linear classes **directions**. Membership in the row span tests
whether a form vanishes on every solution, by Gaussian elimination. A product
is affine on that solution space precisely when one input or their sum is
constant. This follows from u² = u and u(1+u) = 0. For independent directions
all four input pairs occur on a two-dimensional affine slice, where their
product has odd parity and any affine function has even parity.

When a product is affine add the corresponding output equation. Two remaining
products on the same two-dimensional plane also give a linear consequence.
Write their equations as uv = z and (au+bv+c)(du+ev+f) = w. The change of
basis has ae+bd = 1. Adding the equations cancels uv, leaving

```text
z + w + (ad+af+cd)u + (be+bf+ce)v + cf = 0.
```

Repeat after every independent row addition. Only linearly many additions
are possible. These consequences preserve the full solution set and the
original gates remain available for the final check.

## Choosing a basis

A cover is a direction subspace meeting every remaining product plane in a
nonzero direction. Assigning values to a basis makes every such product
affine, since a plane has just the three nonzero directions u,v,u+v.
Conversely a plane disjoint from the cover stays two-dimensional on each
cell. This establishes the dimension criterion for making all individual
products affine with one common list of queries.

Greedily pack planes disjoint from the span already packed. They form a
direct sum. If p planes were packed, a cover contains p independent lines,
one from each. Their entire 2p-dimensional ambient sum hits every plane by
maximality. Thus p ≤ d ≤ 2p for the optimum d. Approximate mode returns
the ambient sum.

### Polynomial test for d = p

A dimension-p cover must be precisely the direct sum of one selected line
from every packed block. In each block label its lines 1,2,3. A plane
intersecting the packed sum in just one line requires that line, so each
nonzero block projection fixes a label. For a plane contained in the sum,
introduce a three-valued variable X naming its chosen line. For each packed
block with label Y, the projection of that line must be zero or equal Y.

* Rank zero gives no constraint.
* Rank two gives a permutation Y = π(X).
* Rank one gives (X = a) or (Y = b) for kernel line a and image line b.

[labels.py](labels.py) and [labels.hpp](labels.hpp) identify permutation
components while translating labels to a representative. Cycles restrict
its allowed labels to fixed points of the composed permutation. Apply all
unary restrictions. For each remaining representative try its allowed
values, propagating the other disjunct whenever an assigned endpoint makes
one disjunct false. A conflict eliminates the trial since all consequences
were forced. At closure every clause touching an assigned variable is
satisfied by an assigned endpoint. Any solution on the remaining variables
can therefore be combined with this trial. In particular an existing full
solution, restricted to those remaining variables, still works. This proves
that committing the first successful trial preserves existence. Each trial
assigns a variable at most once, and there are at most three trials per
representative.

### Completing the search

For increasing limits p through 2p−1, maintain a stack of independent
directions and work in their quotient. The stack size plus a fresh packing
bounds the required dimension from below. Prune above the limit, use the
polynomial test at equality, and otherwise branch on the three lines of
one residual plane. Every extension must contain one of these in the
quotient. An empty packing completes the cover. When all limits fail the
2p fallback is optimal. Stack depth is at most 2p, so search terminates.

Enumerate the 2^D value vectors on the chosen D basis forms. Independence
modulo rows and constants guarantees each cell is consistent before product
equations are added. Within a cell substitute each now-affine product and
add its output row. Further restrictions preserve those equalities. A
consistent final linear system gives a model. Rejecting every cell rules
out every model, since each lies in one enumerated cell.

## Cost and observations

There are O(n) gates and variables for n bytes. Dense Python rows are bit
vectors. Dense C++ rows are sorted lists of indices. Both modes may store
O(n²) words including the projected relations and therefore require a host
address space sufficient for quadratic memory. The [streaming Python
variant](rank.md) uses O(n) words, or O(n log(n+2)) bits, by regenerating
relations and bounding elimination fill. That variant trades time for space.

With a minimum cover there are O(3^d) search nodes across all limits by
summing geometric tree sizes, then at most 2^d cells. The approximate
mode skips the cover search and visits at most 2^(2p) cells. Each stage
has polynomial overhead. For example with dense indexed pivot rows,
symmetric difference costs O(n) and a full reduction O(n²). Saturation
requires O(n²) gate examinations. Even comparing each gate to O(n)
representatives gives O(n⁵) work. A tight test needs O(n²) projections
and O(n) label trials scanning at most O(n²) arcs each. Thus O(n⁵) per
node or cell is a conservative dense algorithmic bound. Big integers and
coefficient vectors are charged by their size. Event totals alone are
insufficient for instruction upper bounds.

* The two copies of an inner product in `twins` have equal corresponding
  products. Cancellation joins the copies even though their wires differ.
  For r=64 the inconsistent instance ends after 64 pair consequences before
  any cell search. The consistent instance accepts in one cell.
* In `cycle`, implications equate all 2r bits. A negative chord forces
  all zeros and a second positive chord would prevent that solution.
  The first r pairs are independent planes. The span of the odd variables
  hits every edge plane, so d=p=r. The solver chooses complemented odd
  variables in these runs. Only the last vector can realize all zeros.
  At r=11 both outcomes used 2,048 cells. The ternary version replaces
  each clause C by C ∨ z and C ∨ ¬z with fresh z. Cancelling the duplicated
  prefix products and then their complementary selector products forces
  the prefix product to zero, recovering the same restriction problem.
* Each disjoint triangle needs two dimensions. The three coordinate planes
  in its three-space have no common nonzero line. Every cover must therefore
  intersect each separate three-space in dimension at least two. Here d=2p,
  and the r=5 SAT case took 3,689 cover search nodes but one cell.

The next issue is to share deductions across many cells or recognize more
joint constraints before enumeration. For example an implication graph
already solves the unpadded cycle family directly.
