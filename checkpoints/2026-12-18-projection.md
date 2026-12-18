# Projection and proof search, 18 December 2026

Start with [AGENTS](../AGENTS.md), [the register](../research/INDEX.md)
and `git log --oneline -12`. Inspect later commits before repeating work.
This continues [the earlier word checkpoint](2026-12-12-word.md).
The target remains deterministic general SAT with T(n) ≤ 2n+10,
n the entire encoded byte size, and linear space.

## Now reproducible

* [Moving window](../research/connect/README.md), commit 189fef0.
  The six-name projection can cross arbitrarily many connected variables
  under a charged window condition. It checks 73,755 valid records.
* [Walsh loss](../research/walsh/README.md), f8ab648 and 03bb6fb.
  Lift a signed difference after an arbitrary number of minimizations.
  Modulus 128 suffices through degree 31 in the original occurrence count.
  Combined Python and C++ checks cover 36,760 valid inputs and 354,689
  intermediate states. Cases outside the representation go to search.
* [Paired parity](../research/paired/README.md), 4d3c0a5.
  Unbounded primal treewidth on ordered grids with 2n+8−23g steps or
  fewer on g links. Both outcomes on the 256×256 examples used
  11,075,592 steps on 8,388,608 bytes. The checker covers 37,279 inputs.
  Reordering is an explicit counterexample to automatic coverage.
* [Mixed proof grammar](../research/grammar/README.md), b49b410.
  80,287 inputs, 5,021 refutations. The separate [extension
  compiler](../research/grammar/ER.md) replaces the 4,096 branches of
  the d=12 example by 36 new variables and 551 resolution steps.
  Unrestricted proof length, construction and decision remain separate.
* [Nonlinear labels](../research/nonlinear/README.md), 4fc2b2f.
  31,749 valid records. The charged ring uses a finite compact identifier
  range. The wider graph theorem and [tests](../research/nonlinear/projection.txt)
  are separate. [PairRepair](../formal/PairRepair.lean) and
  [SignedProjection](../formal/SignedProjection.lean) passed the clean
  build in 0f7a83b.
* [Transversals](../research/quartic/README.md), d8a7349.
  For groups sorted by increasing width dᵢ the precise proof degree in
  the stated calculus is maxᵢ(dᵢ+g−i). A minimally unsatisfiable
  16-variable example has a 340-step resolution proof and requires
  degree 7 for the specified Boolean closure. This is specific to the
  encoding and product rule. See [reading record](../research/leads.md).

## Recheck from the root

Use Lean 4.36.0, Python 3.12 and a C++17 compiler. Add `set -o pipefail`
in Bash. The primary verification suite reports 259 public theorems.
Research directories have separate checks. They have separate scopes,
including mathematical invariants that have yet to be related formally
to an execution on bytes.

~~~sh
python3 formal/check.py
python3 -m research.connect.verify
python3 -m research.walsh.check | diff -u research/walsh/tests.txt -
python3 -m research.paired.verify
python3 -m research.paired.check | diff -u research/paired/check.txt -
python3 -m research.paired.bench | diff -u research/paired/bench.csv -
python3 -m research.grammar.check | diff -u research/grammar/check.txt -
python3 -m research.grammar.check_ring | diff -u research/grammar/ring.txt -
python3 -m research.nonlinear.check | diff -u research/nonlinear/check.txt -
python3 -m research.nonlinear.check_projection | diff -u research/nonlinear/projection.txt -
python3 -m research.nonlinear.check_across | diff -u research/nonlinear/across.txt -
python3 -m research.quartic.check | diff -u research/quartic/tests.txt -
~~~

## Next obligations

1. Verify the disjoint choice argument on ordinary CNF in Lean. Charge
   recognition and count missing transversals without generating absent
   assignments. Include repeated rows and very long names.
2. Move beyond one scope. Deduplicate equal exclusions, project entire
   fibers and retain the labels at every shared boundary. Test cycles,
   stars with wide domains and simultaneous deletions.
3. For Walsh elimination, seek conditions permitting exact absolute
   values without a table exponential in the local difference rank.
4. Connect direct families constructively. A dispatch or a second scan
   needs its own instruction count. Do not add costs from different
   encodings, assume a decomposition, or extrapolate from benchmark rates.
   Full search outside current classes remains exponential. No publication
   until the gates in AGENTS are met.
