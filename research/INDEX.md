# Research register

The objective and evidence protocol are in [AGENTS.md](../AGENTS.md).
All operation counts use [MODEL.md](../MODEL.md) unless stated otherwise.

| Question | Strongest evidence | Boundary |
|---|---|---|
| Can any algorithm meet 2n + 10? | [Lean refutation](../formal/Budget.lean) on two-clause inputs | The pre-existing [scalar byte machine](../MODEL.md) with explicit branches. No implication for P versus NP. |
| Does a first-occurrence, false-first prefix search decide every CNF? | [Lean proofs](../formal/README.md) of both outcomes and an exact full-tree family | Correct on decoded input. Exponential in the number of slots in the worst case. |
| Can small summaries continue by low-degree zero or sign tests? | [Dimension and degree lower bounds](algebra/rank.md), finite checks reproduced | Restricted algebraic tests. Adaptive random access can evade them. |
| Can affine branching plus separate projections always be small? | [Written obstruction](structure/affine-covers.md) | Explicit cells with the specified equations, moments or decomposable circuits. Joint reasoning can evade it. |

Open lines are tracked in the [resume checkpoint](../checkpoints/2026-12-12-resume.md).
Finite tests and representation bounds do not resolve P versus NP.
