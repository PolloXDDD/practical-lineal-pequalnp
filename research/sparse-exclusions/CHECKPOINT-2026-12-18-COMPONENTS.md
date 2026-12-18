# 2026-12-18: one-pass affine graph projection

The [component projection](AFFINE-COMPONENTS.md) reduces all columns
with one or two occurrences in one exact batch before global sparse
elimination. Exhaustive projection and shuffled raw prism controls pass.
The [prior ordering counterexample](AFFINE-ORDER.md) remains a distinct
baseline; this pass is not a fix for arbitrary high-occurrence columns.

Next target high-occurrence cores with no graph edges, or investigate
whether repeated reductions admit an amortized bound that also accounts
for intermediate support traffic.
