# Research register

The objective and evidence protocol are in [AGENTS.md](../AGENTS.md).
All operation counts use [MODEL.md](../MODEL.md) unless stated otherwise.

| Question | Strongest evidence | Boundary |
|---|---|---|
| Can missing choices be recognized without building the product? | [Direct 2n+10 program](productbudget/README.md), [Lean CNF proof](productlean/README.md) | Full coverage uses ordered groups and exclusion tuples. |
| Can sparse exclusions leave an exact cyclic Boolean core? | [Sparse block reduction](sparse-exclusions/README.md), [private-block projection and 2-SAT residual](sparse-exclusions/LEAF-CORE.md) | Normalized tables only; raw DIMACS recognition and the instruction budget remain open. |
| How much polynomial degree is needed for disjoint choices? | [Exact threshold and resolution proof](quartic/README.md) | A specific encoding with strict multiplication premises. [Source review](leads.md). |
| Can nonlinear terms cancel across distant clauses? | [Charged ring](nonlinear/README.md) and [graph projection](nonlinear/projection.md) | Ring bound assumes the compact range. Graph projection has a separate analysis. |
| Can extensions be found together with a proof? | [Mixed grammar](grammar/README.md) and [parity compiler](grammar/ER.md) | Linear on the stated families. General guard enumeration grows exponentially. |
| Can unbounded treewidth fit the budget? | [Paired shared-parameter pass](paired/README.md) reaches 2n+8−23g | Explicit ordering and label identities are checked. |
| Can loss be optimized with small residues? | [Signed Walsh lift](walsh/README.md), [Lean proof](../formal/WalshLoss.lean) | The local span and support caps may trigger full search. |
| Can a fixed set of variables move? | [Sliding projection](connect/README.md) with a charged shift condition | Variables forgotten on successful runs never return. |
| Can two registers extend the mask test? | [Six-name classes](dual/README.md) with a 2n+9 bound | A tail assignment or a witness on the first six names. |
| How far can two word masks reach? | [General binary solver with a 2n+8 direct class](word/README.md), Lean semantics and differential tests | Compact literal streams with either a uniform-tail model or a contradiction in the first five names. |
| Can a direct scan work on the original ASCII bytes? | [Charged SIMD listing with guarded subtraction](stream/README.md), paired kernels and Lean checks | Two direct conditions with size thresholds, plus an exact continuation. |
| Are signed block identifications complete with exceptions? | [Constructive recursion](../formal/BlockSearch.lean) with pairs of clauses | The number and total size of exception branches need control. |
| Can matching shrink the search? | [Projection onto unmatched clauses](reductions/README.md), linear working storage | Shared terminal choices still require search. |
| Can we avoid materializing eliminated clauses? | [Lazy q-Horn conflict elimination](eliminate/README.md) | A single node under an explicit weighting condition. |
| Can we count without constructing the model set? | [Parity and quadratic sums](global/README.md), polynomial for logarithmically many deletions in the specified family | Exponential factors can occur outside that class. |
| Can a shared affine basis handle many interactions? | [Minimum-dimension test, approximation and sparse rank solver](joint/joint.md) | The eventual basis dimension can still be large. |
| What happens with a one-byte register-addressed load? | [Lean bound](../formal/Compact.lean) on two-clause inputs | The pre-existing [scalar byte machine](../MODEL.md) with explicit branches. No implication for P versus NP. |
| Does packing help on the sensitivity examples? | [A 30-instruction test program](packed/README.md) and an explicit failure outside its promise | Different input interface. Only the specified two-clause digit family. |
| Does a first-occurrence, false-first prefix search decide every CNF? | [Lean proofs](../formal/README.md) of both outcomes and an exact full-tree family | Correct on decoded input. Exponential in the number of slots in the worst case. |
| Can small summaries continue by low-degree zero or sign tests? | [Dimension and degree lower bounds](algebra/rank.md), finite checks reproduced | Restricted algebraic tests. Adaptive random access can evade them. |
| Can affine branching plus separate projections always be small? | [Written obstruction](structure/affine-covers.md) | Explicit cells with the specified equations, moments or decomposable circuits. Joint reasoning can evade it. |
| Are low-order cube overlaps sufficient? | [An exact order bound, separating pairs and adaptive query obstruction](covers/README.md) | Access restricted to intersection sizes. |
| Can an affine change always shrink a tensor representation? | [Written rank bound](global/obstruction.md) on support covers | Requires explicit intermediates before all clauses have been processed. |
| Do adaptive parity queries suffice with low-degree joint algebra? | [Proof and finite graph certificate](joint/flow.md) | Polynomial-calculus leaves. A specialized flow recognizer bypasses the bound. |

See the [current checkpoint](../checkpoints/2026-12-18-projection.md) for pending work.
Finite tests and representation bounds do not resolve P versus NP.
