# Research register

The objective and evidence protocol are in [AGENTS.md](../AGENTS.md).
All operation counts use [MODEL.md](../MODEL.md) unless stated otherwise.

| Question | Strongest evidence | Boundary |
|---|---|---|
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

See the [current checkpoint](../checkpoints/2026-12-12-word.md) for pending work.
Finite tests and representation bounds do not resolve P versus NP.
