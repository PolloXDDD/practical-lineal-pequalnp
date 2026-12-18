# Nonlinear equations with shared parameters

A [scalar word program](physical.txt) accepts every valid CNF in the
[existing binary encoding](../word/MODEL.md). Its first pass recognizes an
ordered ring of nonlinear constraints with arbitrarily reused parameters
within the stated identifier range. **Both answers cost at most 2n+10 on
that family**, including recognition and sorting. A mismatch transfers
to the original [general solver](../word/README.md) with full accounting.
The unrestricted search can still take exponential time.

The [general projection](projection.md) explains the graph principle
behind the construction. It works on more general connected graphs and
Boolean functions. Its complexity bounds are separate from the charged
ring program. The [Lean 4.36 module](Ring.lean) checks the twelve-clause gate law,
the XOR criterion for arbitrary closed chains, the symbolic label
identities for one and two child blocks, and local correctness and
one-bit repair of the four-edge construction. [All nine theorems](lean.txt)
are free of axiom dependencies. The graph theorem, multiplicity test,
time ledger and implementation correspondence have written proofs and
finite tests. We make no claim of priority or complete machine verification.

## Exact family

There are g gates with 2 ≤ g ≤ 2²⁹. At gate i, with indices starting at
zero, the relation over the field of two elements is

    X_i + X_((i+1) mod g) + T_j = Y_p Y_q + c.

Here 0 ≤ j < g, 1 ≤ p < q < 2³⁰ and c is one bit. Variables X_i, T_j and
Y_p have positive integer names 4i+1, 4j+3 and 2p respectively. These
sets are disjoint. Any number of gates may share a T, a product variable,
or both product variables. A pair of variable names can be as far apart
as the 30-bit range permits. The encoding uses one 32-bit word per signed
literal or clause terminator. The upper bound on g comes from the wire
names, so this particular fast family has a finite maximum size. Arbitrary
sparse and extended names are legal at the solver input.

Let Z be the next wire. For (r,u) in order 00, 01, 10, 11 take B = Z
when r = 0 and ¬Z otherwise. Define D from T_j and u by the same rule.
Take A = X_i when c+r+u = 1 modulo two, and ¬X_i otherwise. Write the
following three clauses in this order, each with its zero terminator.

    A  B  D   Y_p
    A  B  D   Y_q
   ¬A  B  D  ¬Y_p  ¬Y_q

Concatenate all twelve clauses of each gate in order. There is no
header, metadata, syntax padding or repetition of the input by the solver.
Each gate costs 4·(5+5+6) = 64 words or 256 bytes. The [generator](family.py)
is for fixtures only. For fixed Z and T_j just one group is active. Its
three clauses force A to equal the complement of the product. This is
equivalent to the displayed equation. All clauses are prime implicates of
that single gate. Dropping one of the three wire or linear literals extends
the forbidden subcube to the opposite parity. Dropping a product literal
extends it to the opposite product value for a suitable choice of the other
product input. Either change excludes a satisfying row of the gate.

## Decision and proof

Fix all shared T and Y bits. Starting from arbitrary X_0, the first g−1
gates determine the remaining wires uniquely. The last gate agrees exactly
when the following function is zero on that assignment.

    P = XOR_i c_i + XOR_i T_(j_i) + XOR_i (Y_(p_i) Y_(q_i)).

If the constant is zero, use all shared bits zero. If the constant is one
and some T coefficient is one, set that T alone. Otherwise a product with
odd multiplicity gives a root by setting exactly its two Y variables.
Ordering p < q ensures no other distinct product survives this assignment.
If all coefficients vanish and the constant is one, no choice can satisfy
the ring. This proves both decisions constructively. It also shows why
simple matching on individual Y occurrences would be insufficient.

## Instruction proof

The fixed program uses the same instruction set and word width as the
[earlier word solver](../word/MODEL.md). The initial program counter is
255. Slots 0 through 254 retain their original absolute addresses, so the
earlier computed jumps remain valid. The [named listing](listing.txt)
and its [25-register version](physical.txt) have identical control flow.
A [liveness check](check.py) visits both successors at every branch and
computes register sets to a fixed point. It verifies that no simultaneous
live variables share a physical location, that no destination overwrites
a different live output, and that only n is required on entry. This is
also the interface at a transfer to slot 0. The old solver initializes
its work cells before reading them.

### Recognition

The empty input exits in five operations. Otherwise a failed length,
range, literal, or delimiter test jumps directly to slot 0. A full gate
read inspects precisely 64 words. The test n mod 256 = 0 and the gate
cursor suffice to ensure every read stays in bounds. The first signed
wire determines c. The program requires the next wire and T literal in
the prescribed positions and validates all later occurrences against
the expected sign patterns, including every clause terminator. The T
code must have residue 6 modulo 8 with a valid index. The two Y codes
must be nonzero increasing multiples of 4. Their shifted indices form
one exact 60-bit key. If the expected wire exceeds the 32-bit range no
input word will pass the equality check. No long-name escape can pass
these tests. Consequently recognition is equivalent to membership in
the stated family. No preprocessed gate list or assumed promise is
supplied to the machine.

Slots 255–263 and 268–273 cost 15. Clearing the g parity cells at
264–267 costs 4g. The 279 slots 274–552 are executed once per gate
except that 278 occurs only at the wrap and 289 only for bias one.
If h gates have bias one the full recognition cost is 16+281g+h,
at most 16+282g. The linear parity cells are toggled, updating a count
of odd cells by removing the old bit and adding the new one. This count
cannot underflow. The suffix immediately returns SAT if the bias XOR
is zero or the count is nonzero. Reaching a sort implies an even g.

### Ordering and testing keys

* **g < 4096.** Slots 553–558 prepare a bottom-up merge sort. Each
  pass starts and ends with nine instructions in total (559–561 and
  600–605). Per run pair, initialization costs at most eight, each
  compared key copied to the destination costs nine, the transition
  to copying the tail costs at most three, each tail key costs six and
  the closing control costs three. A lone final run costs less. Thus
  at most 9+16g per pass, since there are at most g/2 pairs including
  any lone run. Sorted runs double in width, so at most twelve passes.
  Slot 606 then jumps to verification.
* **g ≥ 4096.** Slots 553–557 and 607–609 cost eight. Six radix passes
  extract successive low-to-high 10-bit digits of the exact 60-bit
  keys. Each pass costs 12 fixed operations, 4·1024 for clearing,
  6·1024 for prefix offsets, 10g for counting and 11g for stable
  scattering. Stability preserves order by all earlier digits. This
  gives 6·(10252+21g) operations, including all pointer exchanges.
* At 653–662 and the output slots, comparison of adjacent pairs in
  sorted order costs at most 4g+4, including a final jump, output and
  halt. Every key count is even exactly when all pairs agree.

For 4 ≤ g < 4096 the total is at most

    16 + 282g + 6 + 12(9+16g) + 1 + 4g + 4 = 478g + 135 ≤ 512g + 10.

For g = 2, a sort requires h = 1. The sole pass uses at most
9 + 8 + 9 + 3 + 6 + 3 = 38, giving at most 579+6+38+1+12 = 636.
An odd g exits before sorting. At g ≥ 4096 the bound is

    16 + 282g + 8 + 6(10252+21g) + 4g + 4 = 412g + 61540 ≤ 512g + 10.

Since n = 256g, both outcomes meet the target. All loops advance bounded
indices or double a bounded width. The work arrays occupy [0,g), [g,2g)
and [2g,3g). Radix bins, when used, occupy [3g,3g+1024). All addresses
fit below 4g, or n/64 words. This plus 25 registers fits the declared
width and linear RAM space. None of the arithmetic exceeds 60 bits for
keys or a constant multiple of n+2 for derived indices and wire values.

On any transfer to the unrestricted solver, charge at most
16+282·floor(n/256) before the old time bound, including short length
exits. Reusing the same address space retains its bound of 26n+15 work
words. No gate or sort information is trusted by the continuation.

## Implementations and reproduction

The [Python kernel](solver.py) compares 16-word chunks against the three
clauses for each (r,u). [C++17](solver.cpp) checks the same entries in
nested loops. Both derive the same bias, odd T bits and sorted key
multiset as the listing. Python tests whether any T bit is set at the
end. The others maintain a count. These tests are equivalent by the
parity invariant above. On a miss both kernels use the same five-name
test and complete search as the word program. The native programs,
external validation, debug counters and test oracle are separate from
the instruction ledger. The interpreter checks memory initialization,
address bounds, shifts, arithmetic and the cap on every recognized run.

Run from the repository root with Python 3.12 and g++ 14.

~~~sh
lean research/nonlinear/Ring.lean | diff -u research/nonlinear/lean.txt -
python3 -m research.nonlinear.program | diff -u research/nonlinear/listing.txt -
python3 -m research.nonlinear.check | diff -u research/nonlinear/check.txt -
python3 -m research.nonlinear.check --quick --sanitize | diff -u research/nonlinear/sanitize.txt -
python3 -m research.nonlinear.bench | diff -u research/nonlinear/bench.csv -
python3 -m research.nonlinear.solver < instance.bin
python3 -m research.nonlinear.vm < instance.bin
g++ -std=c++17 -O3 research/nonlinear/solver.cpp -o /tmp/ring-sat
/tmp/ring-sat < instance.bin
~~~

The [full run](check.txt) checks 31,749 valid instances with repetitions
and 12 malformed adapter inputs. It covers all 663 instruction slots.
The exhaustive gate domain uses all 2- and 3-gate sequences with j in
range and all 4-gate sequences with j in {0,1}. Product indices range
over the three pairs from {1,2,3} and all biases are used. All 26,712
of these instances were compared with independent truth columns. The
2,224 single-word substitutions keep the final delimiter and must fail
recognition. Nonspecialized controls include sparse and extended names.
The 20 large random-key cases use the coefficient certificate above.
[Instrumented native tests](sanitize.txt) cover the shorter suite.
[Benchmarks](bench.csv) record identical-size SAT/UNSAT pairs through
32,768 gates, including the merge/radix boundary. The last UNSAT input
uses 13,529,189 instructions on 8,388,608 bytes. Finite checks support
the implementations, with the mathematical guarantees proved separately.
