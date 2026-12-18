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
| [Disjoint choices](research/productbudget/README.md) | **2n+10** for every ordered subset of exclusions on any number of four-choice groups. [Lean checks the CNF criterion](research/productlean/README.md). | Group arbitrary scopes and handle unsorted full covers. |
| [Paired parity](research/paired/README.md) | **2n+8−23g** on g ordered links with arbitrarily long parameters. This includes grids of unbounded treewidth. | Recognize more orders and shared functions within the same budget. |
| [Moving window](research/connect/README.md) | **2n+10** on all inputs using names 1–6 and a connected class with arbitrarily many names under an explicit shift budget. | Control arbitrary returns to forgotten variables. |
| [Nonlinear shared labels](research/nonlinear/README.md) | **2n+10** on ordered rings of nonlinear gates in the stated compact range. | Charge a wider graph decomposition and extend the identifier range. |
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

## Algorithms and proof search

[Walsh projection](research/walsh/README.md) computes exact minimum loss
with a modular bound on the change caused by one variable. It derives
the ordered parity pass above. On 131,072-variable grids the charged
program used 11,075,592 of 16,777,226 allowed instructions for each
outcome. The general transform still has limits on intermediate size.

[A mixed grammar](research/grammar/README.md) constructs models or
resolution proofs. Its [extension compiler](research/grammar/ER.md)
handles a family with two distant uses of each parameter. For
[disjoint choices](research/quartic/README.md) we obtain an exact
degree formula and an independently verifiable 340-step resolution
proof of a small example needing degree seven in the studied calculus.
[Reading notes](research/leads.md) distinguish the source claims from
what has been checked locally.

## Verify and resume

* [Research objective and working protocol](AGENTS.md)
* [Research register](research/INDEX.md) with proofs, algorithms and counterexamples
* [Lean 4 verification](formal/README.md)
* [Latest checkpoint](checkpoints/2026-12-18-projection.md)
* [Earlier checkpoints](checkpoints/)

From the root with Python 3, a C++17 compiler and Lean 4.36.0 on PATH, run

```sh
python3 formal/check.py
python3 -m research.paired.verify
python3 -m research.quartic.check
python3 -m reference.check --quick --lean --sanitize
python3 -m research.dual.check --quick --sanitize
python3 -m research.stream.verify
python3 -m research.stream.check --no-native
```

Scientific publication remains gated on a complete algorithm, cost proof,
paired implementations and corresponding formal verification.
