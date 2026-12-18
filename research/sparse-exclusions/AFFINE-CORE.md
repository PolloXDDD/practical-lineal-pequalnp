# Affine tables without an uncharged sparse-to-dense expansion

The [parity rings](RAW-DIMACS.md) stalled the earlier forest and 2-SAT routes
even though one family is SAT and the other UNSAT. The new affine fallback
recognizes all Boolean affine relations represented as complete forbidden-row
tables, not just explicitly labeled XOR equations. It also rejects
non-affine relations rather than silently replacing them with their span.

## Recognition and density gate

For arity k, a nonempty proper affine set has at most 2^(k-1) points; the
whole cube is a separate case. Thus a nonempty forbidden table with fewer
than 2^(k-1) distinct rows cannot define a proper affine set. Reject that
case by comparing a bit length, before constructing or enumerating 2^k.
Empty forbidden tables are universal. For any table that passes the
nonempty density gate, the full cube has at most twice as many points as
there are explicit forbidden rows. Enumerating it therefore does not
create an exponentially larger intermediate than the input table.

An all-forbidden table is a contradiction. Otherwise anchor at an allowed
tuple a, construct a basis for differences x xor a of allowed tuples, and
compare the observed allowed count to 2^rank. Containment in the affine
span and equality of finite cardinalities imply exact equality. Read out
linear equations from the linear residual map after basis reduction.
The subset of the raw normalized residual recognized here passes to sparse
GF(2) elimination. Non-affine tables are sent back to the existing fallback;
an early contradiction from affine tables alone remains sound.

## Reproduction and cost

Run:
```sh
python3 research/sparse-exclusions/affine_core.py
python3 research/sparse-exclusions/dimacs_core.py
```

An independent ternary closure test checked all 256 relations; the adapter
recognized 52, including the empty relation (an affine-system contradiction).
Reconstructed tuples agreed exactly. The global fallback agreed with brute
force in 2,048 generated networks. Raw shuffled DIMACS parity rings with
6, 12, 96, and 1,536 blocks were decided on both sides. For 1,536 blocks in
original factor order, consistent rows reached width 4 with 12,276 support
entries touched during row XORs; the flipped case reached width 3 with 5,627.
That meter excludes pivot scans, normalization, extraction and other costs;
it is not an instruction count or a prediction for other orderings.

There is still no general linear-time claim for affine systems: sparse
pivot supports can grow. The density gate controls only local tuple
recognition, not elimination fill-in or raw-byte cost. A next experiment
should compare factor and variable orderings on the same sparse system and
publish concrete growth examples before pricing a full algorithm.

[An exact order-pair counterexample](AFFINE-ORDER.md) shows quadratic
row reductions even when every support stays at width three.

The raw adapter now applies a [graph projection of columns with degree at most two](AFFINE-COMPONENTS.md) before sparse elimination.
