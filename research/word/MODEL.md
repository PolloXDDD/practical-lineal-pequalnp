# Word program and input conventions

**Target for this experiment** — decide all finite CNF formulas, measured
from their resident binary literal stream. n counts every byte, including
all clause terminators and any extended words. The target stays 2n+10.
This is a separate encoding from [ASCII DIMACS](../../MODEL.md).
No claim about DIMACS includes a free conversion. Use the ASCII parser
when starting from DIMACS and charge it separately.

## Literal stream

This is a conventional array of fixed-width 32-bit codes with a canonical
escape for longer identifiers. Each entry occupies four little-endian bytes.
There is no header, end marker for the whole file, alignment padding between
clauses, or replicated input. Length is supplied by the caller.

* Every clause ends with word 0. An empty clause consists of that one word.
  The empty formula has zero bytes.
* For positive integer identifier v and sign bit s (one for negative), set
  a = 2v+s. If a fits in 32 bits, store it as one word. Words 0 and 1
  cannot arise as such literal codes.
* For a ≥ 2^32 emit word 1 followed by the base-2^31 digits of a, least
  significant first. Set the high bit of each nonfinal digit, leave it
  clear on the last digit and forbid a leading zero in the expansion.
  There is no limit on the number of digits. No aliasing is allowed.

For example (1 ∨ ¬2) ∧ (3) occupies the five words 2, 5, 0, 6, 0.
All magnitudes, sparse names, repeated occurrences, tautologies, clause
widths, clause orders and both decisions are allowed. As in the original
question the decision algorithm receives a valid instance. The executable
adapter also offers a separate validation pass. It is outside the counted
program. A bound for a different convention, including validation or bytes
on disk, requires a new accounting.

## Instruction set

The input is resident at aligned byte addresses. A zero-extending 32-bit
read at a register address is one operation. Advancing the address is a
separate operation. Work memory is separate and word addressed. Work loads
must follow initialization. Registers have width

    w = max(64, ceil(log2(256(n+2)))).

This is the scalar word model with a 64-bit minimum width and ordinary
aligned 32-bit input reads. Addition, subtraction and logical shifts have
unsigned w-bit semantics. Each instruction is one of

* one load of an input cell, one work load, or one store,
* one copy, add, subtract, comparison, Boolean AND/OR or legal shift,
* one branch testing a register against zero, one direct or register
  indirect jump to an instruction address, output of one bit, or halt.

Each noncontrol operation falls through. There is no implicit loop.
Operands may be registers or fixed literals from the finite program.
A literal always fits 64 bits. In the short path, the logical masks are
repeated bit runs or one circular bit run, as in 64-bit logical immediates.
All control flow, including indirect jumps, is explicit. No array of
truth tables can be read from uninitialized work memory. Any work table
used by the continuation must first be built by charged instructions.
A register-indirect jump uses the computed address in instruction slots.
The machine executes a single fixed program for all n. Nothing analogous
to a formula evaluation, parallel SAT search or unbounded arithmetic is
an instruction. The host simulator's timing is a different quantity.
