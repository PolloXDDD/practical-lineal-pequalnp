# 2026-12-18: sparse exclusions and residual cores

Starting point: main a29052356118b5821e2e9c04d8b87c7166df07cd, in particular the ordered disjoint-choice result. The [technical note](README.md) gives the sparse forest and peeling arguments, relates them to prior work, and distinguishes the prototype from a byte-level solver.

Command: `python3 research/sparse-exclusions/check.py`

Observed: 16,384 exhaustive forest cases; 5,000 random trials (seed 20261218), with 1,914 coarse and 2,577 refined decisions checked against exhaustive search. All assertions and structural fixtures passed. No Lean proof or scalar instruction count yet.

Next measurable step: report residual blocks, factors and incidences before and after coarse/refined peeling; compare a hidden partition to singletons, account for recognition cost separately, and record at least one irreducible family. Keep public claims limited to what the code and proof actually establish.
