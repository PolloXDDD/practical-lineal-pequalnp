# Linear-time SAT research

**Open goal — decide general SAT in at most 2n + 10 instructions and
O(n) space.** The algorithm must be deterministic and exact on both SAT and
UNSAT inputs. Here n is the full encoded length in bytes. No algorithm
in this repository yet proves the general bound or settles P versus NP.

## Progress toward the bound

The current priority is to **reach the bound** on an ordinary machine with
word loads. We count address arithmetic, all input processing, control flow,
working storage, arithmetic at the precision used, output and termination.
The [model notes](MODEL.md) distinguish different instruction sets.
A result about one RAM configuration does not carry over automatically to
another.

| Research direction | What is established | What remains |
|---|---|---|
| [Two-register program](research/dual/README.md) | On binary inputs including arbitrarily long names, **2n+9** for SAT with a model uniform from name 6 onward or UNSAT witnessed on 1–6. [Lean checks the decision and path bound](formal/DualCost.lean). | Grow the direct classes and verify instruction-level correspondence. |
| [Scalar word program](research/word/README.md) | On compact binary input, at most **2n+8** for SAT models uniform from name 5 onward or UNSAT witnessed entirely on names 1–5. [Lean checks both decisions](formal/WordBounds.lean). | Extend the direct test to more names and long codes. The general continuation still branches. |
| [ASCII DIMACS with SIMD](research/stream/README.md) | The same tests work on arbitrary decimal names in the original byte stream. The **2n+10** guarantee starts at 319 bytes for this SAT class and 375 bytes for this UNSAT class. | Reduce startup and handle more cases in one pass. |
| [Eight-byte input loads](research/challenge/README.md) | An explicit program fits the budget for a restricted family of two-clause files. | Extend coverage and account for recognizing a fast case on unrestricted input. |
| [Signed variable substitutions](research/blocks/PLAN.md) | [Lean checks](formal/BlockSearch.lean) complete recursion with exceptions witnessed by pairs of clauses. | Bound the cost of the resulting search over all formulas. |
| [General SAT reference](reference/README.md) | Python, C++ and a [fully costed instruction listing](reference/ram/README.md) agree in differential tests. Lean proves the mathematical search correct. | Its worst case is exponential in the number of used variables. |

The programs above take unrestricted input and select their direct cases
during execution. [The binary benchmarks](research/word/bench.csv) include
a one-million-variable SAT clause decided in 8,000,016 instructions on
4,000,004 bytes. They also record the cost when a case goes to search.
The [ASCII benchmarks](research/stream/bench.csv) count the original bytes.
Each program uses its own documented encoding and instruction set.

## Verify and resume

* [Research objective and working protocol](AGENTS.md)
* [Research register](research/INDEX.md) with proofs, algorithms and counterexamples
* [Lean 4 verification](formal/README.md)
* [Latest checkpoint](checkpoints/2026-12-12-word.md)
* [Earlier checkpoints](checkpoints/)

From the root with Python 3, a C++17 compiler and Lean 4.36.0 on PATH, run

```sh
python3 formal/check.py
python3 -m reference.check --quick --lean --sanitize
python3 -m research.dual.check --quick --sanitize
python3 -m research.stream.verify
python3 -m research.stream.check --no-native
```

Scientific publication remains gated on a complete algorithm, cost proof,
paired implementations and corresponding formal verification.
