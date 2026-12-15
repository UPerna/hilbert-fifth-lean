module

public import Fifth.Dyadic
public import Fifth.Dimension
public import Fifth.Cartan

/- Adapted for this modular Lean port by UPerna with OpenAI assistance.
See NOTICE and SOURCES.md for origins and modifications. -/
@[expose] public section

/- Assembly by UPerna with Codex, GPT-6.3 Astra.
R1 by tkaiman, R1.H3 by yhay81, R1.H2 sources and notices in Fifth/Analytic.lean.
Source: https://github.com/fufuminiuno-create/open-math-agents/blob/dbb9f2ca0f0c45933b0a0fbf51043c186a7c43e3/proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R2.H3.lean#L10253-L10299
The dyadic NSS theorem of fufuminiuno-create uses the earlier contributions
cited in that file including UPerna, longvvy, William7743 and harfe. -/
theorem FifthProof.h1 : OMA.R_Hilbert5_hilbert_fifth_problem_R1.H1 := by
  intro n H _ _ _ _ _ _
  exact H3Proof.manifold_nss (G := H) n

/-- Hilbert's fifth problem. Every Hausdorff topological group charted over real
Euclidean space of dimension `n` is continuously isomorphic to a real-analytic
Lie group of dimension `n`. The given group need not be connected or second countable. -/
theorem Hilbert5.hilbert_fifth_problem {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}
    [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] :
    Nonempty (LieGroupPresentation G n) := by
  exact OMA.R_Hilbert5_hilbert_fifth_problem_R1.main FifthProof.h1 FifthProof.h2 FifthProof.h3
