# 2026-12-18: from raw DIMACS to singleton Boolean cores

Start from [the private-block checkpoint](CHECKPOINT-2026-12-18-LEAF.md).
The [raw adapter note](RAW-DIMACS.md) records the normalization proof, raw
controls and stalled cyclic parity families.

Run from the repository root:
```sh
python3 research/sparse-exclusions/check.py
python3 research/sparse-exclusions/leaf_core.py
python3 research/sparse-exclusions/dimacs_core.py
```

All three passed. Scope is exact partial decision, without a machine
instruction ledger, a general positive bound or Lean verification. The next
target is recognizing affine tables and checking the residual costs.
