# Project low-occurrence XOR columns by a graph walk

Given explicit normalized GF(2) rows, put an equation at each graph
vertex. A variable occurring in two rows is an edge between them; one
occurring in just one row is an edge to a dummy vertex where no equation
is imposed. Variables occurring at least three times are retained.
Zero-occurrence variables are irrelevant. Parallel edges are allowed.

For every connected component not containing the dummy, XOR its original
equations. All its edge variables appear twice and cancel, leaving a
single equation on the retained variables. A component containing the
dummy imposes no equation. Drop the tautology 0 = 0; keep 0 = 1.

## Exactness for every retained assignment

Fix such an assignment and subtract its contributions from each row's
right-hand side. For a component with no dummy, the XOR of the new
right-hand sides must be zero since each edge contributes twice.
Conversely, root a spanning tree in the component and set all non-tree
edges to zero. In postorder, set the edge from each non-root vertex to
its parent so the vertex's equation holds. At the root, the zero total
parity gives the last equation automatically. Rooting at the dummy, if
present, instead gives unconditional extendability because that vertex
has no equation. This is also a witness reconstruction rule; this
decision prototype does not store and return the witness.

A graph walk and consistent parity toggles require one pass over the
explicit rows and incidences, with linear time and space in that
normalized representation using dense normalized IDs and touched-ID
marks (or expected time for this Python hash implementation). The
aggregate support may be wider than an original row, but total output
entries cannot exceed retained input occurrences. A second pass might
find new degree-one or degree-two columns; this experiment does not
iterate or charge recognition, parsing, or the remaining elimination
against the bound. A minimum column degree of three can leave the entire
core untouched. No 2n+10 raw-byte instruction claim follows.

## Reproduce

```sh
python3 research/sparse-exclusions/check_affine_components.py
python3 research/sparse-exclusions/affine_order.py
python3 research/sparse-exclusions/dimacs_core.py
```

Every binary 3-by-3 matrix and RHS is checked against brute-force
extendability: 5,832 retained assignments in all. The raw adapter
enables the pass; the optional no-prepass mode is retained for
[order comparisons](AFFINE-ORDER.md). Testing also checks the adapter
does not mistake an affine prefix for a solution of a non-affine core.

A prism has two cycles joined by matching edges. One equation per
vertex and one variable per edge yield ternary XOR rows, but every
variable appears twice. The test permutes names, literals and clauses.
At 2,048 vertices and 3,072 edges, the graph pass sees 6,144 input
entries and leaves no Gaussian row XORs, versus 2,047 without the pass.
Both the consistent and single-flip variants reduce to a parity check,
and neither private-leaf projection nor 2-SAT decides them first.
The old XOR count is not a wall-clock speed measurement.

[Row-overlap contraction](AFFINE-OVERLAP.md) handles a degree-four test family that survives this pass intact.
