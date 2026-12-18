# Sparse negative tables on implicit block domains

Experimental, exact partial decision procedure on **normalized tables**, not a general DIMACS solver. The prototype returns `None` if its reduced factor incidence graph still contains a cycle. No `2n+10` instruction claim is made.

## Interface

Blocks have disjoint Boolean variable sets. A block of width k has 2^k possible labels, represented implicitly. A factor's rows list **forbidden** tuples on its scope; duplicates do not add exclusions. A CNF clause that mentions each bit exactly once (after normalization) for every block it touches forbids one complete tuple. Group equal scopes into a single table. The prototype receives those scopes and rows already identified; it does not infer a partition, parse variable names, or charge conversion from ASCII DIMACS. Clauses that do not fully specify each touched block cannot in general be given a single full forbidden row.

## Two exact rules

**Sparse tree messages.** Root an incidence tree at a block. Independent child block subtrees contribute their sets of allowed labels. For a fixed parent label a, their Cartesian product is precisely the assignments available to this factor. Count only distinct forbidden rows with parent label a whose child labels survive. The parent label is impossible exactly when these rows exhaust that product. A block combines restrictions from child factors by union of excluded labels. If a subtree has no surviving label, the entire instance is unsatisfiable. All nonempty products can be saturated at the number of rows + 1: beyond this value no fiber can cover the product. Starting at 1, the capped product can be computed by repeatedly adding the prior product up to each multiplicand or the cap. Each addition raises the accumulator, so over one factor there are at most as many additions as rows, plus a pass over the children. Check zero children-domain sizes before saturation; an empty product is one.

**Extension-preserving peeling.** Let c(F,x) be the maximum number of distinct forbidden values of x in any fiber of incident factor F, with all other coordinates of F fixed. If the size of x's domain strictly exceeds the sum of incident c(F,x), every assignment to the other blocks can extend to x: their forbidden union has size at most that sum. Delete x and all its incident factors, and update neighboring budgets. A coarse bound uses each table's full row count. The refined prototype interns prefix and reversed-suffix chains, and counts their paired IDs at each omitted column to get all exact fiber maxima without copying every omitted tuple. The global time for coarse peeling and the forest pass is linear in normalized tuple entries and incidences **counting set/map operations abstractly**; the refined interning also performs linearly many such operations. The Python prototype uses hash tables; this is not a deterministic worst-case word-RAM bound or an instruction ledger. Domain sizes are compared against small counts without materializing them.

In a 32-block clique with 32 labels per block and equality forbidden along each edge, each table has 32 rows but each neighbor forbids at most one label. The refined rule peels the whole clique; the coarse rule does not. A Boolean odd cycle with inequality constraints is UNSAT and stalls both rules. That example prevents treating stalled local support as a SAT answer.

## Reproduction

Run `python3 research/sparse-exclusions/check.py` from the repository root. Seed: 20261218. Exhaustive evaluator comparisons cover 16,384 three-block forest cases and 2,577 decided cases in the 5,000 seeded-input refined run (1,914 decided by the coarse variant). The script independently checks fiber counts and tests duplicate rows, nullary constraints, wide factors, and a 100,000-bit implicit block.

The negative-table counting principle is related to [Making Simple Tabular Reduction Work on Negative Table Constraints](https://cdn.aaai.org/ojs/8519/8519-13-12047-1-2-20201228.pdf); tree propagation and width-based backtrack-free reasoning have [classical antecedents](https://www.cs.cmu.edu/~arielpro/mfai_papers/jacm82.pdf). This note records an adaptation to this project, not a priority claim.

Next: quantify residual size on controlled instances with hidden block assignments and planted small or large cores; include scrambled clauses, duplicates and both decisions. Then assess a deterministic normalization path and budget before any end-to-end bound is claimed.

## Follow-up

[Private blocks and a cyclic 2-SAT residual](LEAF-CORE.md) adds an exact
projection that preserves full forbidden fibers instead of dropping factors.
The normalized controls include padded even and odd cycles and a work bound
on repeated projection.

[Raw DIMACS controls](RAW-DIMACS.md) now recover the lifted cyclic test
without supplied blocks and show an irreducible pair of parity-ring families.

[Affine residuals](AFFINE-CORE.md) now handle the parity rings. The density
gate prevents uncharged expansion of sparse negative tables; the global
elimination cost remains separate.
