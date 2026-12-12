# General SAT research

**P versus NP remains open.** No polynomial-time SAT solver has been found
here. The requested cap of **2n + 10 instructions is impossible in the
repository's fixed scalar byte model**, even with unlimited working storage.
The conclusion depends on the input and instruction conventions. It does
not exclude a larger linear constant or a different input interface.

[The finite-program proof](formal/Scalar.lean) counts input reads, register
addresses and loop control. The [stronger theorem](formal/Compact.lean)
works at every length n ≥ 21 and gives an explicit test. A program of P
instructions fails the requested bound in the worst case whenever
**2n > 65P + 54**. The base formula needs only variable 1. Its first clause
contains repeated positive 1s and its second clause forces 1 false. Even
changing a space in `1 1` to produce the legal variable `111` can make the
formula SAT. [Read the proof and scope](formal/README.md#every-byte-length-using-only-three-small-identifiers).

The same obstruction holds for [short Horn clauses at every sufficiently
large input length](research/ram/README.md). A [packed input experiment](research/packed/README.md)
shows how eight-byte reads can meet the cap on a specific promise. That
program fails on other valid inputs.

## Reproduce and continue

* [Research objectives and continuity protocol](AGENTS.md)
* [Input, machine and operation costs](MODEL.md)
* [Research register](research/INDEX.md)
* [Lean 4 verification](formal/README.md) of the instruction bound and an
  exact reference search with an exponential worst case for both outcomes
* [Current checkpoint](checkpoints/2026-12-12-scalar.md)
* [Resume checkpoint](checkpoints/2026-12-12-resume.md) and
  [initial checkpoint](checkpoints/2026-12-11-start.md)

With Python 3 and Lean 4.36.0 on the path, run `python3 formal/check.py`
from the root. No paper or paper PDF will be produced before all discovery,
implementation, proof and verification requirements are satisfied.
