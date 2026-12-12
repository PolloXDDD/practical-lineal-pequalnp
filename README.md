# Linear-time SAT research

**Open goal — decide general SAT in at most 2n + 10 instructions and
O(n) space.** The algorithm must be deterministic and exact on both SAT and
UNSAT inputs. Here n is the full encoded length in bytes. No algorithm
in this repository yet proves the general bound or settles P versus NP.

## What we are building

The current priority is to **reach the bound** on an ordinary machine with
word loads. We count address arithmetic, all input processing, control flow,
working storage, arithmetic at the precision used, output and termination.
The [model notes](MODEL.md) distinguish different instruction sets.
A result about one RAM configuration does not carry over automatically to
another.

| Research direction | What is established | What remains |
|---|---|---|
| [Eight-byte input loads](research/challenge/README.md) | An explicit program fits the budget for a restricted family of two-clause files. | Extend coverage and account for recognizing a fast case on unrestricted input. |
| [Signed variable substitutions](research/blocks/PLAN.md) | [Lean checks](formal/Blocks.lean) a decision-preserving rule with exceptions witnessed by pairs of clauses. | Bound the cost of the resulting search over all formulas. |
| [General SAT reference](reference/README.md) | Python, C++ and a [fully costed instruction listing](reference/ram/README.md) agree in differential tests. Lean proves the mathematical search correct. | Its worst case is exponential in the number of used variables. |

## Verify and resume

* [Research objective and working protocol](AGENTS.md)
* [Research register](research/INDEX.md) with proofs, algorithms and counterexamples
* [Lean 4 verification](formal/README.md)
* [Latest checkpoint](checkpoints/2026-12-12-packed.md)
* [Earlier checkpoints](checkpoints/)

From the root with Python 3, a C++17 compiler and Lean 4.36.0 on PATH, run

```sh
python3 formal/check.py
python3 -m reference.check --quick --lean --sanitize
python3 -m research.challenge.check
```

Scientific publication remains gated on a complete algorithm, cost proof,
paired implementations and corresponding formal verification.
