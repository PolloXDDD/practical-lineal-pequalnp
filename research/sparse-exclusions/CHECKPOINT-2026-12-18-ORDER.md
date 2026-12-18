# 2026-12-18: affine ordering control

The [affine fallback](AFFINE-CORE.md) decides the previous parity rings.
The [order control](AFFINE-ORDER.md) keeps variables, clause multiset
and maximum support width fixed, yet changes row XORs from quadratic to
linear in the number of variables. Both raw SAT and UNSAT cases are
verified. No production pivot change was made.

Next isolate degree-one equations without explicit units, then test
whether prioritizing short constraints provably reduces work or merely
moves the bottleneck. The global target and machine cost model are unchanged.
