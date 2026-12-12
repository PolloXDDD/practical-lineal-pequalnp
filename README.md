# General SAT research

**P versus NP remains open.** No polynomial-time SAT solver has been found
here. The requested cap of **2n + 10 instructions is impossible in the
repository's fixed scalar byte model**, even with unlimited working storage.
The conclusion depends on the input and instruction conventions. It does
not exclude a larger linear constant or a different input interface.

[The Lean theorem for finite programs](formal/Scalar.lean) uses two clauses. If the same
long decimal variable name occurs throughout a positive clause, a negative
unit on that name makes the file UNSAT. Changing one digit in any occurrence
in the positive clause makes it SAT. Almost every byte can matter. Counting
reads, register addresses and loop control proves the obstruction.
[Read the argument and its limits](formal/README.md#the-byte-machine).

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
* [Resume checkpoint](checkpoints/2026-12-12-resume.md) and
  [initial checkpoint](checkpoints/2026-12-11-start.md)

With Python 3 and Lean 4.36.0 on the path, run `python3 formal/check.py`
from the root. No paper or paper PDF will be produced before all discovery,
implementation, proof and verification requirements are satisfied.
