# Projecting private blocks and deciding a cyclic Boolean residual

Scope: normalized finite negative tables as in [the prototype](README.md).
This adds a reduction to the coarse/refined peel and a decision procedure for
a Boolean unary/binary residual. It does not recognize blocks from raw CNF,
claim a 2n+10 bound, or decide arbitrary remaining cores.

## Exact rule and work bound

A block that occurs only in factor F constrains the rest only through F.
Let U be any set of such blocks, and let K be the product of their domain
sizes. For a retained tuple r, its original forbidden rows with retained
coordinates r are a subset of the K extensions of r to U. Therefore r is
forbidden after existentially eliminating U exactly when that fiber contains
K **distinct** rows. The proof makes no acyclicity assumption. If every
retained tuple is allowed, remove F. A forbidden empty tuple means UNSAT.
The condition differs from the previous peel: when a full fiber exists,
dropping the entire factor would falsely accept some assignments.

Normalize width-zero blocks first: each has the fixed label 0. Every actual
private-block projection then has K >= 2. Surviving fibers have disjoint
preimages and use K old rows each, so at most floor(R/K) of R rows survive.
Since scope length never increases, successive projections on a factor scan
at most twice its original number of tuple cells in total. Projecting a large
domain requires only testing the sum of widths against the bit length of R.
The prototype charges initial normalization separately and records projected
tuple cells. The grouping analysis counts map operations, not Python or
deterministic word-RAM instructions. The implication graph and SCC stage
use linear graph work on the normalized Boolean unary/binary core.

This is a special case of [bucket elimination](https://ics.uci.edu/~dechter/publications/r76A.pdf)
with a sparsity bound for negative tables. The residual stage is the standard
[2-SAT implication-graph criterion](https://www.mat.uniroma2.it/~pasquale/dida/aa2223/asd2/aspvall1979linear.pdf):
a variable and its negation cannot belong to the same strongly connected
component. Each forbidden Boolean row gives one unary or binary clause.
The project-specific point is that the normalized input may initially have
high-arity factors and an incidence cycle, while giving an exact 2-SAT
residual after projection.

## Controls and results

Every cycle edge forbids equal endpoint labels. Lift both forbidden pairs
over four private Boolean labels, resulting in 32 forbidden rows per edge.
Use arbitrary row order and repeat a row. The previous refined deletion plus
forest method abstains; the new projection recovers exactly both original
rows per edge without altering the cycle. Columns below count distinct
rows; the four columns are blocks, factors, incidences and rows.

| Cycle | Before | After | Decision | Projected tuple cells read |
| ---: | --- | --- | --- | ---: |
| 32 | 160 / 32 / 192 / 1,024 | 32 / 32 / 64 / 64 | SAT | 6,144 |
| 33 | 165 / 33 / 198 / 1,056 | 33 / 33 / 66 / 66 | UNSAT | 6,336 |
| 128 | 640 / 128 / 768 / 4,096 | 128 / 128 / 256 / 256 | SAT | 24,576 |
| 129 | 645 / 129 / 774 / 4,128 | 129 / 129 / 258 / 258 | UNSAT | 24,768 |

Run `python3 research/sparse-exclusions/leaf_core.py` from the repository root.
With seed 20261218, all 10,000 random input/residual pairs agreed with brute
force. The 2-SAT stage decided 9,100 of these generated cases (including
trivial ones), all agreeing with brute force, and separately agreed on all
4,096 assignments of binary relations to the edges of a three-block cycle.
This is a correctness stress test, not a coverage estimate for arbitrary CNF.

Next: recognize complementary leaf fibers directly in a stream of Boolean
clauses without inventing extra input syntax. Use non-duplicated ternary
cores and count conversion, grouping and dispatch before benchmarking the
repository's constant.
