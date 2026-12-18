# Reading record and independent checks, 18 December 2026

These are leads, with the scope of each claim kept separate from the
proofs in this repository. Public projects were inspected read-only.
The supplied manuscripts were consulted as research material. No
external solver or proof library was run as evidence for these results.

## What needs to be proved for a polynomial closure?

[The quartic project](https://github.com/zizorobotics/pvsnp/tree/070b9714df4b44ade0f29bc90f80e4e588ff3e7d)
reports a benchmark of 4,825 cases. Its own table has 3,115 UNSAT,
1,697 SAT and 13 timeouts. The key distinction is between a bound on the
number of rows and the statement that every unsatisfiable instance
yields the constant 1. For example,
[Closure4Port](https://github.com/zizorobotics/pvsnp/blob/070b9714df4b44ade0f29bc90f80e4e588ff3e7d/lean/Closure4Port.lean)
bounds basis length and an expression counting work with a quartic
monomial bound. The result about `BuiltM 1` in
[PCHajosBudget](https://github.com/zizorobotics/pvsnp/blob/070b9714df4b44ade0f29bc90f80e4e588ff3e7d/lean/PCHajosBudget.lean)
has a derivability premise.

We traced the [generic inequality entry point](https://github.com/zizorobotics/pvsnp/blob/070b9714df4b44ade0f29bc90f80e4e588ff3e7d/experiments/quartic_bridge_SAT_full.py)
to its exact input indicators and multiplication rule. The implementation
documents a partial protocol. Our [16-variable example](quartic/README.md)
independently establishes a gap for that entry point, an exact
proof-degree formula, and an efficient alternative rule on the same
examples. No universal claim about another encoding follows.

## Proof search, sizes and decision

* [OpenGoat](https://github.com/open-goat/pequalnp-proofs/tree/4db4bf951404b36631eab8311508cfb712268273)
  explicitly separates checked statements from a resolution of P versus NP.
  [FromResolution](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Search/Helpers/RUPWitness/FromResolution.lean)
  relates resolution and reverse unit propagation. This motivates keeping
  the proof checker independent of the generator. See also the
  [Walsh leads](walsh/sources.md) and our [ER compiler](grammar/ER.md).
* [Papers](https://opengoat.com/papers) includes note 85. The supplied
  *Counting tools for reread-bounded branching programs on bipartite
  independent sets*, v0.1.0, presents individual statements with evidence
  labels including “judge verdict, no in-house recheck”. In its model a
  skipped vertex constrains neighbors and a forbidden pair of bits removes
  one of four patterns. In a SAT projection many forbidden sets overlap.
  Counts can be subtracted directly only for disjoint events, for example
  distinct complete tuples on one common scope. A reread bound on
  branching programs is a different restriction from a word RAM.
* [Open Math](https://github.com/kolinhuang0427/open-math-results/tree/313fcff443d5470f67193aefae7e4f8baecf1ca0)
  lists 570 results and 65 Lean formalizations, explicitly separating
  internal verification from external review. Its [regular resolution
  entry](https://github.com/kolinhuang0427/open-math-results/blob/313fcff443d5470f67193aefae7e4f8baecf1ca0/targets/cai-2610.02047-plog-reg/PROOF.md)
  proposes length k²(v+m)·2^O(w log(w+2)) at partially log-weighted
  incidence treewidth w and width k. The dependence on both parameters
  matters. The [linear k-CNF entry](https://github.com/kolinhuang0427/open-math-results/blob/313fcff443d5470f67193aefae7e4f8baecf1ca0/targets/scheder-0708.2336-explicit-linear-kcnf/PROOF.md)
  uses “linear” for a restriction on how clause supports intersect.
  The [dense random entry](https://github.com/kolinhuang0427/open-math-results/blob/313fcff443d5470f67193aefae7e4f8baecf1ca0/targets/muller-1101.3970-dense-3cnf-weaker-tc0/PROOF.md)
  concerns a distribution. None of these statements gives a worst-case
  linear search bound on arbitrary clause lists.
* [Mira-Cult's 285-state construction](https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/p-equals-np-285)
  describes a nonhalting machine with 570 transitions and a claimed
  equivalence between finitely many designated events and P = NP.
  An arbitrarily long observed quiet interval does not establish the
  infinite-run property. Its interface audit suggests checking the actual
  input, termination and event being counted in every formal statement.

## Components and costs

* Ye, Chu and Zhang, [Graph Isomorphism with an Excluded Topological
  Minor](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/),
  [source snapshot](https://github.com/xuda-ye-math/Graph-Isomorphism-Exclude/tree/392a6292fb1e334d731507f6a13508ab5a0e69f3).
  The supplied paper claims h^O(log h) v^O(1) bit cost on graphs excluding
  a subdivision of K_h. The useful design is to retain a boundary
  labeling when comparing components and to specify how equal rows
  combine. For SAT, the same forbidden tuple listed twice contributes one
  exclusion. Two different tuples with equal scope contribute two. For
  loss minimization, duplicate clauses instead have additive cost.
* The supplied manuscript titled *The Exponential Time Hypothesis Is
  False*, Theorem 1.1, claims fixed-k exact counting with v declared
  variables, m clauses, (v+m)^O_k(1)·2^O_k(v log log v / √log v) bit
  cost and polynomial space. Its attribution and proof have not been
  independently established here. Even this bound leaves a superpolynomial
  factor. Sections 2–3 motivate sharing summaries over components. For
  existence of one model, a truncated count of available choices can
  suffice when only an explicit list of exclusions will be subtracted.
* Yingchareonthawornchai and Zuzic, [Constant-Time Dynamic Dictionaries
  Need Randomness](https://arxiv.org/abs/2612.15100v1), Theorem 1.1 in
  the supplied version, concerns online deterministic membership with
  O(N) cells, a universe of about N² and sequences of up to 2N insertions
  and lookups. Its stated Ω(N log log log N) probe bound has specific
  quantifiers. Our input is static. Offline buckets and the [bit
  trie](word/solver.py) make their access and initialization costs explicit.
* The [kzoacn/math index](https://github.com/kzoacn/math/tree/35a9c813a692d6082cd4529753c92be8271028f2)
  separates theorems about correctness, bounds and machine models. Only
  that reporting convention is relevant here. No cryptographic method or
  claim from the accompanying 2612.02490v1 preprint is used.

## Identifying the submitted versions

SHA-256 values for the five submitted files, without redistributing them.

| Material | SHA-256 |
|---|---|
| Graph isomorphism | `8440fe999d4f25b7816cec99789934258bbfc87c95da6070246e7d3a70272940` |
| Note 85 | `799e293c8524cd8e671bbc6a39aa135082b03ab8f32695ae058c84b750fe3c9d` |
| Dictionaries | `5ddaa01ab17bab702e57e96bebc063147abd42cce3379998febac536c92f9f65` |
| ETH manuscript | `5b1612dc2eebb2cad5b4cbe62d1fed2982f01ab1908c26f70010a651487e8123` |
| 2612.02490v1 | `af5a6c247bea95d7fc763b8bfd0779175419698b8810b00827b5e3d5a443b946` |
