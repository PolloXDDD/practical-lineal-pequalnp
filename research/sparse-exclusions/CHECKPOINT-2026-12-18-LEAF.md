# 2026-12-18: private-block projection and cyclic cores

Start from the earlier [sparse-exclusion checkpoint](CHECKPOINT-2026-12-18.md).
The [follow-up](LEAF-CORE.md) proves the fiber rule and geometric scan bound,
and preserves a planted even/odd control separating artificial arity from a
genuine cycle. Existing coarse/refined deletion tests still pass.

Reproduce both suites from the root:
```sh
python3 research/sparse-exclusions/check.py
python3 research/sparse-exclusions/leaf_core.py
```

No raw-CNF recognizer, machine budget or Lean integration yet. Next compare
unnamed singleton normalization with supplied-block controls, especially
non-duplicated ternary cores where no private variable can be projected.
