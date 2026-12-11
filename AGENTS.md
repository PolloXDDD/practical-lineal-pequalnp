# Research instructions and continuity protocol

## Objective

Find a genuinely new deterministic exact algorithm for general Boolean SAT
that decides both outcomes for every valid instance, in worst-case time
T(n) <= 2n + 10 and O(n) space. Here n is the complete encoded input size.
Fix an ordinary, uniform, realistic machine and encoding before timing a
candidate. Count input, parsing, indexing, control flow, output, allocation,
data structures and arithmetic at their actual precision. No implicit giant
words, free tables, hidden preprocessing, padding tricks, oracles, unlimited
parallelism, unproved assumptions or external SAT solvers.

The target includes practical, equivalent Python and C++ implementations,
proofs of correctness, completeness, termination, time and space, independent
reproducible tests and benchmarks, and a matching Lean 4 formalization with
no extra axioms or proof holes. An unrestricted polynomial-time solution
would already settle P versus NP. Do not confuse that milestone with the
stronger target. Do not write a paper or generate a paper PDF before all
the requested discovery, proof, implementation and verification gates pass.

## Start or resume

1. Read this file, README.md, the most recent checkpoint linked there, and
   the history since that checkpoint. Check branch and working tree. Preserve
   others' edits. Reproduce the latest relevant result before expanding it.
2. Check the hypothesis register and previous counterexamples. If reopening
   a failed route, identify the changed assumption or stronger technique.
3. Split work into independent lines when agents are available. Give each
   clear ownership of paths. Share theorems, instances and failure modes.
   Have one integrator check conclusions and commit coherent milestones.
4. Develop proofs and adversarial tests together. Define the exact invariant,
   representation, scope and cost. Seek minimal and scalable counterexamples.
   Compare against an independent exhaustive oracle on explicitly delimited
   finite domains. Include both outcomes, degenerate inputs and hard families.
   Preserve scripts, parameters, seeds, tool versions, raw results and commands.
   Never infer an asymptotic bound or general theorem from finite tests.
5. State whether each result is a conjecture, refuted, proved on paper,
   kernel-checked, or only observed. Separate algorithm-specific obstacles
   from general lower bounds. Verify any claims of novelty against prior work.

## Checkpoint and publish

Commit useful units frequently to this repository. Keep README.md accurate.
Record hypotheses, results, failures, evidence, remaining gaps and next
experiments in tracked notes. At each handoff add a dated checkpoint with
the current starting point, commands, outcomes and unresolved obligations.
Check that changes reached the intended remote branch without overwriting
concurrent work. Do not commit credentials, machine-local paths, build caches,
binaries, or unrelated files. Keep research reproducible from a fresh checkout.
