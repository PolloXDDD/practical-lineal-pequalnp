# Research register

The objective and evidence protocol are in [AGENTS.md](../AGENTS.md).
All operation counts use [MODEL.md](../MODEL.md) unless stated otherwise.

| Question | Strongest evidence | Boundary |
|---|---|---|
| Can any algorithm meet 2n + 10? | [Lean refutation](../formal/Compact.lean) on two-clause inputs | The pre-existing [scalar byte machine](../MODEL.md) with explicit branches. No implication for P versus NP. |
| Does packing help on the sensitivity examples? | [A 30-instruction test program](packed/README.md) and an explicit failure outside its promise | Different input interface. Only the specified two-clause digit family. |
| Does a first-occurrence, false-first prefix search decide every CNF? | [Lean proofs](../formal/README.md) of both outcomes and an exact full-tree family | Correct on decoded input. Exponential in the number of slots in the worst case. |
| Can small summaries continue by low-degree zero or sign tests? | [Dimension and degree lower bounds](algebra/rank.md), finite checks reproduced | Restricted algebraic tests. Adaptive random access can evade them. |
| Can affine branching plus separate projections always be small? | [Written obstruction](structure/affine-covers.md) | Explicit cells with the specified equations, moments or decomposable circuits. Joint reasoning can evade it. |
| Are low-order cube overlaps sufficient? | [An exact order bound, separating pairs and adaptive query obstruction](covers/README.md) | Access restricted to intersection sizes. |
| Can an affine change always shrink a tensor representation? | [Written rank bound](global/obstruction.md) on support covers | Requires explicit intermediates before all clauses have been processed. |
| Do adaptive parity queries suffice with low-degree joint algebra? | [Proof and finite graph certificate](joint/flow.md) | Polynomial-calculus leaves. A specialized flow recognizer bypasses the bound. |

See the [current checkpoint](../checkpoints/2026-12-12-scalar.md) for pending work.
Finite tests and representation bounds do not resolve P versus NP.
