# Hilbert’s fifth problem

In a Hausdorff topological group, multiplication and inversion are continuous. Suppose that a neighbourhood of each point looks like an open subset of real Euclidean space of dimension *n*. Can we put analytic coordinates on the group that make multiplication and inversion real analytic?

This Lean formalization proves the classical affirmative answer of Gleason, Montgomery and Zippin. It gives a continuous group isomorphism with continuous inverse onto a real-analytic Lie group of the **same dimension**. This formulation lets the analytic presentation use a different carrier. It does not assert that every original chart is analytic.

## The claim to audit

[Challenge.lean](Challenge.lean) imports only Mathlib modules. It defines what counts as a Lie group presentation and states `Hilbert5.hilbert_fifth_problem`. The single `sorry` is the deliberate Challenge placeholder. [Solution.lean](Solution.lean) imports the actual proof development, with its own copy of the presentation definition. It has no import of the Challenge or of an unfinished theorem from Formal Conjectures.

The input ranges over groups in any universe. There is no assumption of connectedness, second countability, smoothness or compactness. Dimension zero includes discrete groups. The output structure records a Hausdorff group with analytic manifold and Lie group instances, and the continuous group isomorphism. The result concerns topological groups themselves. The Hilbert–Smith conjecture about actions on manifolds lies outside the claim.

## How the proof fits together

1. [Reduction](Fifth/Reduction.lean) shows that the identity component is open and admits a small model in the lowest universe. This is where the proof can work with a connected group without changing the final hypotheses.
2. [Newman](Fifth/Newman.lean), [Cyclic](Fifth/Cyclic.lean) and [Dyadic](Fifth/Dyadic.lean) establish a neighbourhood of the identity containing no nontrivial subgroup. The proof uses prime-order exclusion, finite-dimensional representations, the local behaviour of repeated squaring and continuous local square roots.
3. [Analytic](Fifth/Analytic.lean) constructs analytic Lie coordinates from the no-small-subgroups property. [Dimension](Fifth/Dimension.lean) compares local charts via invariance of domain. Padding with zero coordinates rules out a continuous injection from an open set into a smaller dimension.
4. [Cartan](Fifth/Cartan.lean) supplies automatic analyticity of continuous group automorphisms. The reduction translates the resulting atlas onto the other components. Analyticity of the conjugation maps makes the group operations analytic across components.

## Reproduction

The release uses Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [manifest](lake-manifest.json) fixes the dependency closure. From a fresh checkout with the toolchain and bubblewrap available, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

[comparator.json](comparator.json) selects exactly the headline theorem. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The comparison and independent-kernel checks concern the formal terms. A reader must still check that the Challenge captures the intended mathematics.

The manual [Palomar workflow](.github/workflows/palomar.yml) calls the registry’s full mechanical preflight for an authorized public snapshot. The workflow records a human-selected relationship. Running the local commands makes no registry submission or authorization declaration.

## Authorship and review

Umberto Perna integrated the proof, including work on the prime-order step, analytic presentation, dimension control and final assembly, with substantial AI assistance. This is a source-based formalization of a known result. There is no claim of novelty or priority. The component proofs have their own authors. [SOURCES.md](SOURCES.md) identifies them, the exact source revisions, the adaptations, and the available model disclosures. [formalization.yaml](formalization.yaml) records the scope and review status. No independent human review of this complete port or endorsement by the cited authors is claimed.

The integration is distributed under [Apache-2.0](LICENSE). The MIT terms on the adapted fixed-point formalizations remain in [NOTICE](NOTICE) and in the sources.
