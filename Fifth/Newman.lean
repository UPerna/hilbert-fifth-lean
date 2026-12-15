module

public import Fifth.Cyclic

/- Adapted for this modular Lean port by UPerna with OpenAI assistance.
See NOTICE and SOURCES.md for origins and modifications. -/
@[expose] public section


/-!
# No small subgroups via dyadic powers
Step Hilbert5.hilbert_fifth_problem.R1.H1.R2.H3

We prove the stronger NSS assertion directly, using the prime-order and connected
abelian arguments from the two sibling submissions as ingredients.

* Trapping plus finite-dimensional representations give a compact K isolated
  among subgroups in the following sense. Some open set containing K contains
  no subgroup escaping K. The normalizer is open, hence K is normal.
* Every sufficiently small compact group has totally disconnected cyclic
  closures by the connected abelian argument. Thus each of its finite-dimensional
  representations has torsion image. Shifted determinants take only countably
  many values there, so the identity component acts trivially. This makes K
  totally disconnected and therefore central.
* If all dyadic powers are sufficiently small, all positive powers stay in an
  isolating neighborhood. At the first exit, split the exponent into a bounded
  multiple of a power of two and a remainder whose first m multiples are earlier
  than the exit. Compactness supplies m. Thus the element belongs to K.
* Equal squares produce an element inverted by a small conjugator. By compactness
  and exclusion of small involutions its dyadic powers stay small. Centrality
  forces it to be trivial. Invariance of domain now gives a continuous local root.
* On a connected neighborhood all root iterates remain small and their images
  shrink to the identity, by separating clopen pieces of K and testing finitely
  many dyadic powers. For an element of a small subgroup all these roots belong
  to K. Each open subgroup of K therefore contains the original element.

## Sources and adaptations
Source: https://github.com/UPerna/open-math-agents/blob/86dc02fa1be541c72c85c69e97b776b4344297d9/proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R2.H1.lean#L15-L4901
UPerna, PR #266347, including longvvy's local Newman theorem as credited below.
Renamed the final theorem H3Newman and shared imports.
Source: https://github.com/fufuminiuno-create/open-math-agents/blob/33cc0bc4df95ee2379dca1f7a5570bfe3e412161/proofs/Hilbert5.hilbert_fifth_problem.R1.H1.R2.H2.lean#L10707-L11739
PR #295149, trapping, dual realization, arcs and cube argument. The spectral
construction is reworked over the complex numbers to separate prescribed elements
and prove character separation directly. For the trapping and dimension arguments
see Goldbring, Hilbert's fifth problem for local groups, Lemmas 6.1, 9.2, 9.3, 9.5,
and Tao, 254A Notes 4, section 5.
Source: https://github.com/lefttosolve2/open-math-agents/blob/884ac09521907d6a1639291234f969d334f81f3b/proofs/mo-382825.lean#L56-L115 (via LTS Wiki)
Evaluation homomorphism only, siddsg7 and the Pontryagin contributors,
shosonoda/pontryagin 4f72437124104369dc18ac380061bc2006f8e392 (Apache 2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/8f1027bc76ee322e0c19a796bed26942371f18dc/proofs/Hilbert5.hilbert_fifth_problem.R1.H2.R1.H3.lean#L4-L3215 (via LTS Wiki)
Brouwer and the dimension obstruction by wispiANt and harfe via PR #295149.
Source: https://github.com/lefttosolve2/open-math-agents/blob/36612476a6679d669904fb2329dc5b6388edacbb/proofs/mo-327142.lean#L3112-L3446
OMAIDom, Kulpa's stable-zero approach to invariance of domain following Tao.
The final argument uses William7743's cyclic closure lemmas from the imported reduction.
-/
section
/- Local Newman and chart normalization adapted from longvvy, Left to Solve PR #225517,
commit f316b84d8c946a0846577ff96030be7c7b6e4792. Based on Newman and Dress.
The wrapper uses that local result for the left-translation action. -/

-- Step Hilbert5.hilbert_smith_conjecture.R1.H2: hypothesis H2 of reduction Hilbert5.hilbert_smith_conjecture.R1
-- Original local theorem by longvvy.

/-!
# Newman's Theorem on Periodic Homeomorphisms of Topological Manifolds (`n ≥ 2`)

We prove M. H. A. Newman's 1931 theorem (*A theorem on periodic transformations of spaces*,
Q. J. Math. **2**, 1–8) for arbitrary connected Hausdorff topological `n`-manifolds (`n ≥ 2`,
without second-countability or smoothness assumptions), following Dress's (1969) cohomological
proof via Smith theory:

1. **Alternating Alexander–Spanier Cohomology**: alternating cochains, coboundary `δ² = 0`,
   prism homotopy operator, and homotopy invariance on compact pairs.
2. **Sperner Cocycle & Kuhn Triangulation**: explicit `(m+1)`-cocycle generating top cohomology
   on cubes, discrete Kuhn Stokes identity, and non-triviality over any nontrivial commutative ring.
3. **Munkres Brickwork & Covering Dimension Vanishing**: finite brickwork covers of order `≤ m + 2`
   on compact subsets of `ℝ^(m+1)` and orbit spaces `K / (ℤ/pℤ)`, yielding cohomology vanishing
   above degree `m + 1`.
4. **Mod-`p` Smith Theory**: transfer/norm exact sequences (`ker σ`, `ker τ`), quotient lifting,
   and top-degree transfer surjectivity `τ : H^(m+1)(K, B; ℤ/pℤ) → H^(m+1)(K/G, B/G; ℤ/pℤ)`.
5. **Local Newman, Connected-Open Top Cohomology, Global Continuation & Main Theorem `H2`**:
   Dress orbit-averaging map yields local fixation on a coordinate ball; Kuhn star cover &
   polygonal pushing proves `H^(m+1)_c(U; R) ≅ R` for bounded connected open `U ⊆ ℝ^(m+1)`;
   Smith transfer surjectivity + `p = 0` in `ℤ/pℤ` forces `interior(Fix(T))` to be closed,
   hence all of `X`; Cauchy's theorem reduces any finite subgroup inside an explicit compact-open
   neighborhood `U ⊆ C(X, X)` of `id` to a prime-order element, forcing `F = ⊥`.
-/

noncomputable section

open scoped BigOperators Topology
open Set Filter Metric

namespace NewmanProof

/-! ## Section 1: Alternating Alexander–Spanier Cohomology -/

abbrev RawCochain (X R : Type*) (k : ℕ) := (Fin (k + 1) → X) → R

def signR {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) : R :=
  ((Equiv.Perm.sign σ : ℤ) : R)

lemma signR_one {R : Type*} [CommRing R] {m : ℕ} :
    signR (R := R) (1 : Equiv.Perm (Fin m)) = 1 := by
  simp [signR]

lemma signR_mul {R : Type*} [CommRing R] {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    signR (R := R) (σ * τ) = signR σ * signR τ := by
  simp [signR, map_mul]

lemma signR_inv {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    signR (R := R) σ⁻¹ = signR σ := by
  simp [signR, Equiv.Perm.sign_inv]

lemma signR_swap {R : Type*} [CommRing R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    signR (R := R) (Equiv.swap i j) = -1 := by
  simp [signR, Equiv.Perm.sign_swap hij]

lemma signR_sq {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    signR (R := R) σ * signR σ = 1 := by
  rw [← signR_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [signR, map_mul, h]

def IsAlt {X R : Type*} [CommRing R] {k : ℕ} (f : RawCochain X R k) : Prop :=
  (∀ x (σ : Equiv.Perm (Fin (k + 1))), f (x ∘ σ) = signR σ * f x) ∧
  (∀ x (i j : Fin (k + 1)), i ≠ j → x i = x j → f x = 0)

lemma isAlt_zero {X R : Type*} [CommRing R] {k : ℕ} :
    IsAlt (0 : RawCochain X R k) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ _ => rfl⟩

lemma isAlt_add {X R : Type*} [CommRing R] {k : ℕ} {f g : RawCochain X R k}
    (hf : IsAlt f) (hg : IsAlt g) : IsAlt (f + g) :=
  ⟨fun x σ => by simp [hf.1 x σ, hg.1 x σ, mul_add],
   fun x i j hij hxy => by simp [hf.2 x i j hij hxy, hg.2 x i j hij hxy]⟩

lemma isAlt_neg {X R : Type*} [CommRing R] {k : ℕ} {f : RawCochain X R k}
    (hf : IsAlt f) : IsAlt (-f) :=
  ⟨fun x σ => by simp [hf.1 x σ], fun x i j hij hxy => by simp [hf.2 x i j hij hxy]⟩

lemma isAlt_sub {X R : Type*} [CommRing R] {k : ℕ} {f g : RawCochain X R k}
    (hf : IsAlt f) (hg : IsAlt g) : IsAlt (f - g) := by
  rw [sub_eq_add_neg]; exact isAlt_add hf (isAlt_neg hg)

lemma isAlt_smul {X R : Type*} [CommRing R] {k : ℕ} (c : R) {f : RawCochain X R k}
    (hf : IsAlt f) : IsAlt (c • f) :=
  ⟨fun x σ => by simp [hf.1 x σ]; ring, fun x i j hij hxy => by simp [hf.2 x i j hij hxy]⟩

lemma isAlt_sum {X R ι : Type*} [CommRing R] {k : ℕ} (s : Finset ι)
    (f : ι → RawCochain X R k) (hf : ∀ i ∈ s, IsAlt (f i)) :
    IsAlt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlt_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isAlt_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isAlt_pullback {X Y R : Type*} [CommRing R] {k : ℕ} (φ : X → Y)
    {f : RawCochain Y R k} (hf : IsAlt f) : IsAlt (fun x => f (φ ∘ x)) :=
  ⟨fun x σ => by simpa [Function.comp_assoc] using hf.1 (φ ∘ x) σ,
   fun x i j hij hxy => hf.2 (φ ∘ x) i j hij (congrArg φ hxy)⟩

def coboundary {X R : Type*} [CommRing R] {k : ℕ} (f : RawCochain X R k) :
    RawCochain X R (k + 1) :=
  fun x => ∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * f (x ∘ i.succAbove)

lemma coboundary_zero {X R : Type*} [CommRing R] {k : ℕ} :
    coboundary (0 : RawCochain X R k) = 0 := by
  ext x; simp [coboundary]

lemma coboundary_add {X R : Type*} [CommRing R] {k : ℕ} (f g : RawCochain X R k) :
    coboundary (f + g) = coboundary f + coboundary g := by
  ext x; simp [coboundary, mul_add, Finset.sum_add_distrib]

lemma coboundary_neg {X R : Type*} [CommRing R] {k : ℕ} (f : RawCochain X R k) :
    coboundary (-f) = -coboundary f := by
  ext x; simp [coboundary, Finset.sum_neg_distrib]

lemma coboundary_sub {X R : Type*} [CommRing R] {k : ℕ} (f g : RawCochain X R k) :
    coboundary (f - g) = coboundary f - coboundary g := by
  rw [sub_eq_add_neg, coboundary_add, coboundary_neg, ← sub_eq_add_neg]

lemma coboundary_smul {X R : Type*} [CommRing R] {k : ℕ} (c : R) (f : RawCochain X R k) :
    coboundary (c • f) = c • coboundary f := by
  ext x
  simp only [coboundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma coboundary_sum {X R ι : Type*} [CommRing R] {k : ℕ} (s : Finset ι)
    (f : ι → RawCochain X R k) :
    coboundary (∑ i ∈ s, f i) = ∑ i ∈ s, coboundary (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coboundary_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coboundary_add, ih]

lemma coboundary_pullback {X Y R : Type*} [CommRing R] {k : ℕ} (φ : X → Y)
    (f : RawCochain Y R k) :
    coboundary (fun x => f (φ ∘ x)) = fun x => coboundary f (φ ∘ x) := by
  ext x; rfl

/-- `δ (δ f) = 0` for any raw cochain `f`. -/
lemma coboundary_coboundary {X R : Type*} [CommRing R] {k : ℕ} (f : RawCochain X R k) :
    coboundary (coboundary f) = 0 := by
  ext x
  simp only [coboundary, Pi.zero_apply, Finset.mul_sum]
  have hsplit : ∀ i : Fin (k + 3),
      (∑ j : Fin (k + 2), (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (j : ℕ) *
        f ((x ∘ i.succAbove) ∘ j.succAbove))) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => (j : ℕ) < (i : ℕ)),
        (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * f ((x ∘ i.succAbove) ∘ j.succAbove)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => (i : ℕ) ≤ (j : ℕ)),
        (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * f ((x ∘ i.succAbove) ∘ j.succAbove)) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k + 2) => (j : ℕ) < (i : ℕ))]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add, mul_assoc]
    · refine Finset.sum_congr (by ext j; simp [not_lt]) fun j _ => ?_; rw [pow_add, mul_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let S₁ := Finset.univ.sigma (fun i : Fin (k + 3) =>
    Finset.univ.filter (fun j : Fin (k + 2) => (j : ℕ) < (i : ℕ)))
  let S₂ := Finset.univ.sigma (fun i : Fin (k + 3) =>
    Finset.univ.filter (fun j : Fin (k + 2) => (i : ℕ) ≤ (j : ℕ)))
  change (∑ p ∈ S₁, (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * f (x ∘ p.1.succAbove ∘ p.2.succAbove)) +
         (∑ p ∈ S₂, (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * f (x ∘ p.1.succAbove ∘ p.2.succAbove)) = 0
  have hbij : (∑ p ∈ S₁, (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * f (x ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ S₂, (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * f (x ∘ p.1.succAbove ∘ p.2.succAbove)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp =>
      ⟨p.2.castSucc, ⟨p.1.1 - 1, by
        simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        omega⟩⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
        Fin.val_castSucc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg (fun q : (i : Fin (k + 3)) × Fin (k + 2) => q.2.1) h
      dsimp at h1 h2
      have hfst : p₁.1 = p₂.1 := Fin.ext (by omega)
      have hsnd : p₁.2 = p₂.2 := Fin.ext (by simpa using congrArg Fin.val h1)
      exact Sigma.ext hfst (heq_of_eq hsnd)
    · intro q hq
      simp only [S₂, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      refine ⟨⟨q.2.succ, ⟨q.1.1, by omega⟩⟩, ?_, ?_⟩
      · simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact Nat.lt_succ_of_le hq
      · exact Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by simp)))
    · intro p hp
      simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      have hcomp : p.1.succAbove ∘ p.2.succAbove =
          p.2.castSucc.succAbove ∘ (⟨p.1.1 - 1, by omega⟩ : Fin (k + 2)).succAbove := by
        funext r
        simp only [Function.comp_apply]
        set q : Fin (k + 2) := ⟨p.1.1 - 1, by omega⟩
        by_cases h1 : r.castSucc < q
        · rw [Fin.succAbove_of_castSucc_lt q r h1]
          have h1' : r.1 < p.1.1 - 1 := h1
          by_cases h2 : r.castSucc < p.2
          · rw [Fin.succAbove_of_castSucc_lt p.2 r h2]
            have h2a : r.castSucc.castSucc < p.1 := by change r.1 < p.1.1; omega
            rw [Fin.succAbove_of_castSucc_lt p.1 r.castSucc h2a]
            have h2b : r.castSucc.castSucc < p.2.castSucc := by change r.1 < p.2.1; exact h2
            rw [Fin.succAbove_of_castSucc_lt p.2.castSucc r.castSucc h2b]
          · have h2le : p.2 ≤ r.castSucc := not_lt.mp h2
            rw [Fin.succAbove_of_le_castSucc p.2 r h2le]
            have h2a : r.succ.castSucc < p.1 := by change r.1 + 1 < p.1.1; omega
            rw [Fin.succAbove_of_castSucc_lt p.1 r.succ h2a]
            have h2b : p.2.castSucc ≤ r.castSucc.castSucc := by change p.2.1 ≤ r.1; exact h2le
            rw [Fin.succAbove_of_le_castSucc p.2.castSucc r.castSucc h2b]
            ext; rfl
        · have h1le : q ≤ r.castSucc := not_lt.mp h1
          rw [Fin.succAbove_of_le_castSucc q r h1le]
          have h1' : p.1.1 - 1 ≤ r.1 := h1le
          have h2le : p.2 ≤ r.castSucc := by change p.2.1 ≤ r.1; omega
          rw [Fin.succAbove_of_le_castSucc p.2 r h2le]
          have h2a : p.1 ≤ r.succ.castSucc := by change p.1.1 ≤ r.1 + 1; omega
          rw [Fin.succAbove_of_le_castSucc p.1 r.succ h2a]
          have h2b : p.2.castSucc ≤ r.succ.castSucc := by change p.2.1 ≤ r.1 + 1; omega
          rw [Fin.succAbove_of_le_castSucc p.2.castSucc r.succ h2b]
      rw [hcomp]
      have hexp : (p.1 : ℕ) + (p.2 : ℕ) = ((p.2.castSucc : ℕ) + (p.1.1 - 1)) + 1 := by
        simp; omega
      rw [hexp, pow_succ]
      ring
  rw [hbij, neg_add_cancel]

/-- Auxiliary permutation moving index `j` down to `i` (`i ≤ j`) in `Fin m`. -/
def moveDown {m : ℕ} (i j : Fin m) : Equiv.Perm (Fin m) :=
  (List.range (j.1 - i.1)).foldl
    (fun σ t =>
      if h : i.1 + t + 1 < m then
        σ * Equiv.swap ⟨i.1 + t, by omega⟩ ⟨i.1 + t + 1, h⟩
      else σ) 1

lemma signR_moveDown {R : Type*} [CommRing R] {m : ℕ} (i j : Fin m) (_hij : i ≤ j) :
    signR (R := R) (moveDown i j) = (-1 : R) ^ (j.1 - i.1) := by
  unfold moveDown
  have hgen : ∀ d (hd : i.1 + d < m),
      signR (R := R) ((List.range d).foldl
        (fun σ t =>
          if h : i.1 + t + 1 < m then
            σ * Equiv.swap ⟨i.1 + t, by omega⟩ ⟨i.1 + t + 1, h⟩
          else σ) 1) = (-1 : R) ^ d := by
    intro d
    induction d with
    | zero => intro _; simp [signR_one]
    | succ d ih =>
      intro hd
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [dif_pos (show i.1 + d + 1 < m by omega), signR_mul, ih (by omega),
        signR_swap (by intro h; simp [Fin.ext_iff] at h), pow_succ]
  exact hgen (j.1 - i.1) (by omega)

/-- On `Fin (k + 2)` with `a < b`, the restriction of `Equiv.swap a b` to `a.succAbove`
matches `b.succAbove` composed with a permutation of sign `(-1)^(b - a - 1)`. -/
lemma succAbove_swap_eq_left {k : ℕ} (a b : Fin (k + 2)) (hab : a < b) :
    ∃ ρ : Equiv.Perm (Fin (k + 1)),
      signR (R := ℤ) ρ = (-1 : ℤ) ^ (b.1 - a.1 - 1) ∧
      (Equiv.swap a b) ∘ a.succAbove = b.succAbove ∘ ρ := by
  have hlt : b.1 - 1 < k + 1 := by omega
  let a' : Fin (k + 1) := ⟨a.1, by omega⟩
  let b' : Fin (k + 1) := ⟨b.1 - 1, hlt⟩
  have ha'b' : a' ≤ b' := by change a.1 ≤ b.1 - 1; omega
  have hgen : ∀ d (hd : a.1 + d < k + 1) (r : Fin (k + 1)),
      (((List.range d).foldl
        (fun s t =>
          if h : a.1 + t + 1 < k + 1 then
            s * Equiv.swap (⟨a.1 + t, by omega⟩ : Fin (k + 1)) ⟨a.1 + t + 1, h⟩
          else s) 1) r).1 =
        if r.1 < a.1 then r.1
        else if r.1 < a.1 + d then r.1 + 1
        else if r.1 = a.1 + d then a.1
        else r.1 := by
    intro d
    induction d with
    | zero =>
      intro _ r
      simp only [List.range_zero, List.foldl_nil, Equiv.Perm.coe_one, id_eq, add_zero]
      split_ifs <;> omega
    | succ d ih =>
      intro hd r
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        dif_pos (show a.1 + d + 1 < k + 1 by omega)]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have ihr := ih (by omega) (Equiv.swap ⟨a.1 + d, by omega⟩ ⟨a.1 + d + 1, by omega⟩ r)
      rw [ihr]
      by_cases h1 : r = ⟨a.1 + d, by omega⟩
      · rw [h1, Equiv.swap_apply_left]
        dsimp
        split_ifs <;> omega
      · by_cases h2 : r = ⟨a.1 + d + 1, by omega⟩
        · rw [h2, Equiv.swap_apply_right]
          dsimp
          split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : r.1 ≠ a.1 + d := fun h => h1 (Fin.ext h)
          have h2' : r.1 ≠ a.1 + d + 1 := fun h => h2 (Fin.ext h)
          split_ifs <;> omega
  refine ⟨moveDown a' b', ?_, ?_⟩
  · have h := signR_moveDown (R := ℤ) a' b' ha'b'
    simpa only [a', b', show b.1 - 1 - a.1 = b.1 - a.1 - 1 by omega] using h
  · ext r
    have hval := hgen (b.1 - 1 - a.1) (by omega)
    set σ := moveDown a' b'
    have hσ : (σ r).1 =
        if r.1 < a.1 then r.1
        else if r.1 < b.1 - 1 then r.1 + 1
        else if r.1 = b.1 - 1 then a.1
        else r.1 := by
      have heq : a.1 + (b.1 - 1 - a.1) = b.1 - 1 := by omega
      simpa only [σ, moveDown, a', b', heq] using hval r
    simp only [Function.comp_apply]
    change (Equiv.swap a b (a.succAbove r)).1 = (b.succAbove (σ r)).1
    by_cases hlt1 : r.1 < a.1
    · rw [if_pos hlt1] at hσ
      have hra : r.castSucc < a := by change r.1 < a.1; omega
      have hub : (σ r).castSucc < b := by change (σ r).1 < b.1; omega
      rw [Fin.succAbove_of_castSucc_lt a r hra, Fin.succAbove_of_castSucc_lt b (σ r) hub]
      have hne1 : r.castSucc ≠ a := ne_of_lt hra
      have hne2 : r.castSucc ≠ b := ne_of_lt (lt_trans hra hab)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hσ.symm
    · by_cases hlt2 : r.1 < b.1 - 1
      · rw [if_neg hlt1, if_pos hlt2] at hσ
        have hra : a ≤ r.castSucc := by change a.1 ≤ r.1; omega
        have hub : (σ r).castSucc < b := by change (σ r).1 < b.1; omega
        rw [Fin.succAbove_of_le_castSucc a r hra, Fin.succAbove_of_castSucc_lt b (σ r) hub]
        have hne1 : r.succ ≠ a := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : r.succ ≠ b := by intro h; have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp; omega
      · by_cases heq3 : r.1 = b.1 - 1
        · rw [if_neg hlt1, if_neg hlt2, if_pos heq3] at hσ
          have hra : a ≤ r.castSucc := by change a.1 ≤ r.1; omega
          have hub : (σ r).castSucc < b := by change (σ r).1 < b.1; omega
          rw [Fin.succAbove_of_le_castSucc a r hra, Fin.succAbove_of_castSucc_lt b (σ r) hub]
          have hrb : r.succ = b := Fin.ext (by simp; omega)
          rw [hrb, Equiv.swap_apply_right]
          exact hσ.symm
        · rw [if_neg hlt1, if_neg hlt2, if_neg heq3] at hσ
          have hra : a ≤ r.castSucc := by change a.1 ≤ r.1; omega
          have hub : b ≤ (σ r).castSucc := by change b.1 ≤ (σ r).1; omega
          rw [Fin.succAbove_of_le_castSucc a r hra, Fin.succAbove_of_le_castSucc b (σ r) hub]
          have hne1 : r.succ ≠ a := by intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : r.succ ≠ b := by intro h; have := congrArg Fin.val h; simp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          simp; omega

lemma succAbove_swap_eq_other {k : ℕ} (a b i : Fin (k + 2)) (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) :
    ∃ ρ : Equiv.Perm (Fin (k + 1)),
      signR (R := ℤ) ρ = -1 ∧
      (Equiv.swap a b) ∘ i.succAbove = i.succAbove ∘ ρ := by
  have hmem : ∀ y : Fin (k + 2), y ≠ i → ∃ r : Fin (k + 1), i.succAbove r = y := by
    intro y hy
    by_cases hlt : y < i
    · refine ⟨⟨y.1, by omega⟩, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt i ⟨y.1, by omega⟩ (by change y.1 < i.1; exact hlt)]
      ext; rfl
    · refine ⟨⟨y.1 - 1, by omega⟩, ?_⟩
      have hle : i ≤ (⟨y.1 - 1, by omega⟩ : Fin (k + 1)).castSucc := by
        change i.1 ≤ y.1 - 1; have : y.1 ≠ i.1 := fun h => hy (Fin.ext h); omega
      rw [Fin.succAbove_of_le_castSucc i ⟨y.1 - 1, by omega⟩ hle]
      ext; dsimp; have : y.1 ≠ i.1 := fun h => hy (Fin.ext h); omega
  obtain ⟨ra, hra⟩ := hmem a hia.symm
  obtain ⟨rb, hrb⟩ := hmem b hib.symm
  have hrab : ra ≠ rb := fun h => hab (by rw [← hra, ← hrb, h])
  refine ⟨Equiv.swap ra rb, signR_swap hrab, ?_⟩
  ext r
  simp only [Function.comp_apply]
  by_cases h1 : r = ra
  · subst h1; rw [hra, Equiv.swap_apply_left, Equiv.swap_apply_left, hrb]
  · by_cases h2 : r = rb
    · subst h2; rw [hrb, Equiv.swap_apply_right, Equiv.swap_apply_right, hra]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hna : i.succAbove r ≠ a := fun h => h1 (Fin.succAbove_right_injective (h.trans hra.symm))
      have hnb : i.succAbove r ≠ b := fun h => h2 (Fin.succAbove_right_injective (h.trans hrb.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hna hnb]

lemma signR_cast {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    signR (R := R) σ = ((signR (R := ℤ) σ : ℤ) : R) := by
  simp [signR]

lemma isAlt_coboundary {X R : Type*} [CommRing R] {k : ℕ} {f : RawCochain X R k}
    (hf : IsAlt f) : IsAlt (coboundary f) := by
  have hswap : ∀ x (a b : Fin (k + 2)), a ≠ b →
      coboundary f (x ∘ Equiv.swap a b) = -coboundary f x := by
    intro x a b hab
    wlog hlt : a < b generalizing a b
    · rw [Equiv.swap_comm]
      exact this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    obtain ⟨ρ₁, hρ₁_sgn, hρ₁⟩ := succAbove_swap_eq_left a b hlt
    have hρ₂ : (Equiv.swap a b) ∘ b.succAbove = a.succAbove ∘ (ρ₁⁻¹ : Equiv.Perm (Fin (k + 1))) := by
      funext r
      have h := congrFun hρ₁ (ρ₁.symm r)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      have h2 := congrArg (Equiv.swap a b) h
      simpa using h2.symm
    have hterm : ∀ i : Fin (k + 2),
        (-1 : R) ^ (i : ℕ) * f (x ∘ Equiv.swap a b ∘ i.succAbove) =
        -((-1 : R) ^ ((Equiv.swap a b i : Fin (k + 2)) : ℕ) *
          f (x ∘ (Equiv.swap a b i).succAbove)) := by
      intro i
      by_cases hia : i = a
      · subst i
        rw [Equiv.swap_apply_left, hρ₁, ← Function.comp_assoc, hf.1, signR_cast, hρ₁_sgn]
        push_cast
        have hexp : (a : ℕ) + (b.1 - a.1 - 1) + 1 = b.1 := by omega
        calc (-1 : R) ^ a.1 * ((-1 : R) ^ (b.1 - a.1 - 1) * f (x ∘ b.succAbove))
            = (-1 : R) ^ (a.1 + (b.1 - a.1 - 1)) * f (x ∘ b.succAbove) := by rw [pow_add]; ring
          _ = -((-1 : R) ^ (a.1 + (b.1 - a.1 - 1) + 1) * f (x ∘ b.succAbove)) := by rw [pow_succ]; ring
          _ = -((-1 : R) ^ b.1 * f (x ∘ b.succAbove)) := by rw [hexp]
      · by_cases hib : i = b
        · subst i
          rw [Equiv.swap_apply_right, hρ₂, ← Function.comp_assoc, hf.1, signR_inv, signR_cast, hρ₁_sgn]
          push_cast
          have hexp : (b : ℕ) + (b.1 - a.1 - 1) + 1 = a.1 + 2 * (b.1 - a.1) := by omega
          calc (-1 : R) ^ b.1 * ((-1 : R) ^ (b.1 - a.1 - 1) * f (x ∘ a.succAbove))
              = (-1 : R) ^ (b.1 + (b.1 - a.1 - 1)) * f (x ∘ a.succAbove) := by rw [pow_add]; ring
            _ = -((-1 : R) ^ (b.1 + (b.1 - a.1 - 1) + 1) * f (x ∘ a.succAbove)) := by rw [pow_succ]; ring
            _ = -((-1 : R) ^ (a.1 + 2 * (b.1 - a.1)) * f (x ∘ a.succAbove)) := by rw [hexp]
            _ = -((-1 : R) ^ a.1 * f (x ∘ a.succAbove)) := by rw [pow_add, pow_mul]; norm_num
        · obtain ⟨ρ, hρ_sgn, hρ⟩ := succAbove_swap_eq_other a b i hab hia hib
          rw [Equiv.swap_apply_of_ne_of_ne hia hib, hρ, ← Function.comp_assoc, hf.1, signR_cast, hρ_sgn]
          push_cast; ring
    change ∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * f (x ∘ Equiv.swap a b ∘ i.succAbove) =
      -(∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * f (x ∘ i.succAbove))
    simp_rw [hterm, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.swap a b) (fun j => (-1 : R) ^ (j : ℕ) * f (x ∘ j.succAbove))
  constructor
  · intro x σ
    induction σ using Equiv.Perm.swap_induction_on generalizing x with
    | one => simp [signR_one]
    | swap_mul σ a b hab ih =>
      have hcomp : x ∘ (Equiv.swap a b * σ : Equiv.Perm (Fin (k + 2))) =
          (x ∘ Equiv.swap a b) ∘ σ := rfl
      rw [hcomp, ih (x ∘ Equiv.swap a b), hswap x a b hab, signR_mul, signR_swap hab]
      ring
  · intro x a b hab hxy
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    obtain ⟨ρ₁, hρ₁_sgn, hρ₁⟩ := succAbove_swap_eq_left a b hlt
    have hfix : x ∘ Equiv.swap a b = x := by
      ext i
      by_cases h1 : i = a
      · subst h1; simp [hxy]
      · by_cases h2 : i = b
        · subst h2; simp [hxy]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hzero_other : ∀ i : Fin (k + 2), i ≠ a → i ≠ b → f (x ∘ i.succAbove) = 0 := by
      intro i hia hib
      have hmem : ∀ y : Fin (k + 2), y ≠ i → ∃ r : Fin (k + 1), i.succAbove r = y := by
        intro y hy
        by_cases hylt : y < i
        · refine ⟨⟨y.1, by omega⟩, ?_⟩
          rw [Fin.succAbove_of_castSucc_lt i ⟨y.1, by omega⟩ (by change y.1 < i.1; exact hylt)]
          ext; rfl
        · refine ⟨⟨y.1 - 1, by omega⟩, ?_⟩
          have hle : i ≤ (⟨y.1 - 1, by omega⟩ : Fin (k + 1)).castSucc := by
            change i.1 ≤ y.1 - 1; have : y.1 ≠ i.1 := fun h => hy (Fin.ext h); omega
          rw [Fin.succAbove_of_le_castSucc i ⟨y.1 - 1, by omega⟩ hle]
          ext; dsimp; have : y.1 ≠ i.1 := fun h => hy (Fin.ext h); omega
      obtain ⟨ra, hra⟩ := hmem a hia.symm
      obtain ⟨rb, hrb⟩ := hmem b hib.symm
      exact hf.2 (x ∘ i.succAbove) ra rb (fun h => hab (by rw [← hra, ← hrb, h]))
        (by simp only [Function.comp_apply, hra, hrb, hxy])
    unfold coboundary
    rw [Finset.sum_eq_add a b hab
      (fun i _ h => by rw [hzero_other i h.1 h.2, mul_zero])
      (fun h => (h (Finset.mem_univ a)).elim)
      (fun h => (h (Finset.mem_univ b)).elim)]
    have hlink : x ∘ a.succAbove = (x ∘ b.succAbove) ∘ ρ₁ := by
      calc x ∘ a.succAbove = (x ∘ Equiv.swap a b) ∘ a.succAbove := by rw [hfix]
        _ = x ∘ ((Equiv.swap a b) ∘ a.succAbove) := rfl
        _ = x ∘ (b.succAbove ∘ ρ₁) := by rw [hρ₁]
        _ = (x ∘ b.succAbove) ∘ ρ₁ := rfl
    rw [hlink, hf.1, signR_cast, hρ₁_sgn]
    push_cast
    have hexp : (a : ℕ) + (b.1 - a.1 - 1) + 1 = b.1 := by omega
    calc (-1 : R) ^ a.1 * ((-1 : R) ^ (b.1 - a.1 - 1) * f (x ∘ b.succAbove)) +
          (-1 : R) ^ b.1 * f (x ∘ b.succAbove)
        = (-1 : R) ^ (a.1 + (b.1 - a.1 - 1)) * f (x ∘ b.succAbove) +
          (-1 : R) ^ (a.1 + (b.1 - a.1 - 1) + 1) * f (x ∘ b.succAbove) := by rw [pow_add, hexp]; ring
      _ = 0 := by rw [pow_succ]; ring

/-- Local vanishing of a raw cochain near a set `S`. -/
def VanishesNear {X R : Type*} [TopologicalSpace X] [Zero R] {k : ℕ}
    (S : Set X) (f : RawCochain X R k) : Prop :=
  ∀ s ∈ S, ∃ U : Set X, IsOpen U ∧ s ∈ U ∧
    ∀ x : Fin (k + 1) → X, (∀ i, x i ∈ U) → f x = 0

lemma vanishesNear_zero {X R : Type*} [TopologicalSpace X] [Zero R] {k : ℕ} (S : Set X) :
    VanishesNear S (0 : RawCochain X R k) :=
  fun _ _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩

lemma vanishesNear_mono {X R : Type*} [TopologicalSpace X] [Zero R] {k : ℕ}
    {S T : Set X} (hST : S ⊆ T) {f : RawCochain X R k} (hf : VanishesNear T f) :
    VanishesNear S f :=
  fun s hs => hf s (hST hs)

lemma vanishesNear_add {X R : Type*} [TopologicalSpace X] [AddZeroClass R] {k : ℕ}
    {S : Set X} {f g : RawCochain X R k}
    (hf : VanishesNear S f) (hg : VanishesNear S g) : VanishesNear S (f + g) := by
  intro s hs
  obtain ⟨U₁, hU₁, hs₁, h₁⟩ := hf s hs
  obtain ⟨U₂, hU₂, hs₂, h₂⟩ := hg s hs
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hs₁, hs₂⟩, fun x hx => ?_⟩
  simp [h₁ x (fun i => (hx i).1), h₂ x (fun i => (hx i).2)]

lemma vanishesNear_neg {X R : Type*} [TopologicalSpace X] [AddGroup R] {k : ℕ}
    {S : Set X} {f : RawCochain X R k} (hf : VanishesNear S f) : VanishesNear S (-f) := by
  intro s hs
  obtain ⟨U, hU, hsU, h⟩ := hf s hs
  exact ⟨U, hU, hsU, fun x hx => by simp [h x hx]⟩

lemma vanishesNear_sub {X R : Type*} [TopologicalSpace X] [AddGroup R] {k : ℕ}
    {S : Set X} {f g : RawCochain X R k}
    (hf : VanishesNear S f) (hg : VanishesNear S g) : VanishesNear S (f - g) := by
  rw [sub_eq_add_neg]; exact vanishesNear_add hf (vanishesNear_neg hg)

lemma vanishesNear_smul {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    (c : R) {S : Set X} {f : RawCochain X R k} (hf : VanishesNear S f) :
    VanishesNear S (c • f) := by
  intro s hs
  obtain ⟨U, hU, hsU, h⟩ := hf s hs
  exact ⟨U, hU, hsU, fun x hx => by simp [h x hx]⟩

lemma vanishesNear_sum {X R ι : Type*} [TopologicalSpace X] [AddCommMonoid R] {k : ℕ}
    {S : Set X} (s : Finset ι) (f : ι → RawCochain X R k)
    (hf : ∀ i ∈ s, VanishesNear S (f i)) : VanishesNear S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesNear_zero S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact vanishesNear_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma vanishesNear_coboundary {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    {S : Set X} {f : RawCochain X R k} (hf : VanishesNear S f) :
    VanishesNear S (coboundary f) := by
  intro s hs
  obtain ⟨U, hU, hsU, h⟩ := hf s hs
  refine ⟨U, hU, hsU, fun x hx => ?_⟩
  unfold coboundary
  exact Finset.sum_eq_zero fun i _ => by rw [h (x ∘ i.succAbove) (fun j => hx _), mul_zero]

lemma vanishesNear_pullback {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero R]
    {k : ℕ} {φ : X → Y} (hφ : Continuous φ) {S : Set X} {T : Set Y} (hmap : Set.MapsTo φ S T)
    {f : RawCochain Y R k} (hf : VanishesNear T f) :
    VanishesNear S (fun x => f (φ ∘ x)) := by
  intro s hs
  obtain ⟨U, hU, hsU, h⟩ := hf (φ s) (hmap hs)
  exact ⟨φ ⁻¹' U, hU.preimage hφ, hsU, fun x hx => h (φ ∘ x) hx⟩

def IsRelCocycle {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    (A : Set X) (f : RawCochain X R k) : Prop :=
  IsAlt f ∧ VanishesNear A f ∧ VanishesNear Set.univ (coboundary f)

def IsRelCoboundary {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    (A : Set X) (f : RawCochain X R k) : Prop :=
  match k with
  | 0 => VanishesNear Set.univ f
  | m + 1 => ∃ g : RawCochain X R m, IsAlt g ∧ VanishesNear A g ∧
      VanishesNear Set.univ (f - coboundary g)

lemma isRelCoboundary_add {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    {A : Set X} {f₁ f₂ : RawCochain X R k}
    (h₁ : IsRelCoboundary A f₁) (h₂ : IsRelCoboundary A f₂) :
    IsRelCoboundary A (f₁ + f₂) := by
  cases k with
  | zero => exact vanishesNear_add h₁ h₂
  | succ m =>
    obtain ⟨g₁, ha₁, hv₁, hd₁⟩ := h₁
    obtain ⟨g₂, ha₂, hv₂, hd₂⟩ := h₂
    refine ⟨g₁ + g₂, isAlt_add ha₁ ha₂, vanishesNear_add hv₁ hv₂, ?_⟩
    have heq : f₁ + f₂ - coboundary (g₁ + g₂) = (f₁ - coboundary g₁) + (f₂ - coboundary g₂) := by
      rw [coboundary_add]; abel
    rw [heq]; exact vanishesNear_add hd₁ hd₂

lemma isRelCoboundary_sub {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    {A : Set X} {f₁ f₂ : RawCochain X R k}
    (h₁ : IsRelCoboundary A f₁) (h₂ : IsRelCoboundary A f₂) :
    IsRelCoboundary A (f₁ - f₂) := by
  cases k with
  | zero => exact vanishesNear_sub h₁ h₂
  | succ m =>
    obtain ⟨g₁, ha₁, hv₁, hd₁⟩ := h₁
    obtain ⟨g₂, ha₂, hv₂, hd₂⟩ := h₂
    refine ⟨g₁ - g₂, isAlt_sub ha₁ ha₂, vanishesNear_sub hv₁ hv₂, ?_⟩
    have heq : f₁ - f₂ - coboundary (g₁ - g₂) = (f₁ - coboundary g₁) - (f₂ - coboundary g₂) := by
      rw [coboundary_sub]; abel
    rw [heq]; exact vanishesNear_sub hd₁ hd₂

lemma isRelCoboundary_sum {X R ι : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    {A : Set X} (s : Finset ι) (f : ι → RawCochain X R k)
    (hf : ∀ i ∈ s, IsRelCoboundary A (f i)) :
    IsRelCoboundary A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    cases k with
    | zero => change VanishesNear Set.univ 0; exact vanishesNear_zero Set.univ
    | succ m =>
      exact ⟨0, isAlt_zero, vanishesNear_zero A, by simpa [coboundary_zero] using vanishesNear_zero Set.univ⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRelCoboundary_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isRelCoboundary_pullback {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommRing R] {k : ℕ} {φ : X → Y} (hφ : Continuous φ)
    {A : Set X} {B : Set Y} (hmap : Set.MapsTo φ A B)
    {f : RawCochain Y R k} (hf : IsRelCoboundary B f) :
    IsRelCoboundary A (fun x => f (φ ∘ x)) := by
  cases k with
  | zero => exact vanishesNear_pullback hφ (Set.mapsTo_univ _ _) hf
  | succ m =>
    obtain ⟨g, ha, hv, hd⟩ := hf
    refine ⟨fun x => g (φ ∘ x), isAlt_pullback φ ha, vanishesNear_pullback hφ hmap hv, ?_⟩
    have heq : (fun x => f (φ ∘ x)) - coboundary (fun x => g (φ ∘ x)) =
        fun x => (f - coboundary g) (φ ∘ x) := by
      ext x; simp [coboundary_pullback]
    rw [heq]
    exact vanishesNear_pullback hφ (Set.mapsTo_univ _ _) hd

/-! ### Ordered Prism Homotopy & Sorting-Permutation Alternation -/

def prismTuple {X Y : Type*} {m : ℕ} (Φ Ψ : X → Y) (x : Fin (m + 1) → X)
    (r : Fin (m + 1)) (i : Fin (m + 2)) : Y :=
  if h : i.1 ≤ r.1 then Φ (x ⟨i.1, by omega⟩)
  else Ψ (x ⟨i.1 - 1, by omega⟩)

def rawPrism {X Y R : Type*} [CommRing R] {m : ℕ} (Φ Ψ : X → Y)
    (f : RawCochain Y R (m + 1)) : RawCochain X R m :=
  fun x => ∑ r : Fin (m + 1), (-1 : R) ^ (r : ℕ) * f (prismTuple Φ Ψ x r)

lemma rawPrism_identity {X Y R : Type*} [CommRing R] {m : ℕ} (Φ Ψ : X → Y)
    (f : RawCochain Y R (m + 1)) (x : Fin (m + 2) → X) :
    coboundary (rawPrism Φ Ψ f) x + rawPrism Φ Ψ (coboundary f) x =
      f (Ψ ∘ x) - f (Φ ∘ x) := by
  unfold coboundary rawPrism
  simp only [Finset.mul_sum]
  -- Expand second sum: ∑ r : Fin (m+2), ∑ i : Fin (m+3), (-1)^(r+i) * f (prismTuple Φ Ψ x r ∘ i.succAbove)
  -- Split inner sum into i < r, i = r, i = r + 1, i > r + 1.
  have hterm : ∀ r : Fin (m + 2),
      (∑ i : Fin (m + 3), (-1 : R) ^ (r : ℕ) *
        ((-1 : R) ^ (i : ℕ) * f (prismTuple Φ Ψ x r ∘ i.succAbove))) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => i.1 < r.1),
        (-1 : R) ^ (r.1 + i.1) * f (prismTuple Φ Ψ x r ∘ i.succAbove)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => r.1 + 1 < i.1),
        (-1 : R) ^ (r.1 + i.1) * f (prismTuple Φ Ψ x r ∘ i.succAbove)) +
      (f (prismTuple Φ Ψ x r ∘ r.castSucc.succAbove) -
        f (prismTuple Φ Ψ x r ∘ r.succ.succAbove)) := by
    intro r
    have hsplit1 :
        (∑ i : Fin (m + 3), (-1 : R) ^ (r : ℕ) *
          ((-1 : R) ^ (i : ℕ) * f (prismTuple Φ Ψ x r ∘ i.succAbove))) =
        ∑ i : Fin (m + 3), (-1 : R) ^ (r.1 + i.1) * f (prismTuple Φ Ψ x r ∘ i.succAbove) := by
      refine Finset.sum_congr rfl fun i _ => ?_; rw [pow_add, mul_assoc]
    rw [hsplit1]
    let A := Finset.univ.filter (fun i : Fin (m + 3) => i.1 < r.1)
    let B := Finset.univ.filter (fun i : Fin (m + 3) => r.1 + 1 < i.1)
    let C : Finset (Fin (m + 3)) := {r.castSucc, r.succ}
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB => by
      simp only [A, B, Finset.mem_filter] at hiA hiB; omega
    have hdisjABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun i hiAB hiC => by
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hiAB hiC
      rcases hiC with rfl | rfl <;> simp at hiAB <;> omega
    have hunion : (A ∪ B) ∪ C = Finset.univ := by
      ext i
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : i.1 < r.1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : r.1 + 1 < i.1
        · exact Or.inl (Or.inr h2)
        · by_cases h3 : i.1 = r.1
          · exact Or.inr (Or.inl (Fin.ext h3))
          · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisjABC, Finset.sum_union hdisjAB]
    congr 1
    have hne : r.castSucc ≠ r.succ := by intro h; have := congrArg Fin.val h; simp at this
    rw [Finset.sum_pair hne]
    have h1 : (-1 : R) ^ (r.1 + r.castSucc.1) = 1 := by
      simp only [Fin.val_castSucc, ← two_mul, pow_mul]; norm_num
    have h2 : (-1 : R) ^ (r.1 + r.succ.1) = -1 := by
      simp only [Fin.val_succ, ← add_assoc, ← two_mul, pow_succ, pow_mul]; norm_num
    rw [h1, h2]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Now telescope the third sum: ∑ r : Fin (m+2), (f (prism r ∘ r.castSucc.succAbove) - f (prism r ∘ r.succ.succAbove))
  have hdiag : ∀ r : Fin (m + 1),
      prismTuple Φ Ψ x r.castSucc ∘ r.castSucc.succ.succAbove =
      prismTuple Φ Ψ x r.succ ∘ r.succ.castSucc.succAbove := by
    intro r; ext j
    simp only [Function.comp_apply, prismTuple]
    by_cases hj : j.1 ≤ r.1
    · have h1 : j.castSucc < r.castSucc.succ := by change j.1 < r.1 + 1; omega
      have h2 : j.castSucc < r.succ.castSucc := by change j.1 < r.1 + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      simp [hj, show j.1 ≤ r.1 + 1 by omega]
    · have h1 : r.castSucc.succ ≤ j.castSucc := by change r.1 + 1 ≤ j.1; omega
      have h2 : r.succ.castSucc ≤ j.castSucc := by change r.1 + 1 ≤ j.1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      have hnot1 : ¬ (j.succ.1 ≤ r.castSucc.1) := by simp; omega
      have hnot2 : ¬ (j.succ.1 ≤ r.succ.1) := by simp; omega
      rw [dif_neg hnot1, dif_neg hnot2]
  have hzero : prismTuple Φ Ψ x 0 ∘ (0 : Fin (m + 2)).castSucc.succAbove = Ψ ∘ x := by
    ext j
    simp only [Function.comp_apply, prismTuple]
    have hle : (0 : Fin (m + 2)).castSucc ≤ j.castSucc := Fin.zero_le _
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hnot : ¬ (j.succ.1 ≤ (0 : Fin (m + 2)).1) := by simp
    rw [dif_neg hnot]; rfl
  have hlast : prismTuple Φ Ψ x (Fin.last (m + 1)) ∘ (Fin.last (m + 1)).succ.succAbove = Φ ∘ x := by
    ext j
    simp only [Function.comp_apply, prismTuple]
    have hlt : j.castSucc < (Fin.last (m + 1)).succ := by
      change j.1 < m + 2; exact j.2
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hle : j.castSucc.1 ≤ (Fin.last (m + 1)).1 := by change j.1 ≤ m + 1; omega
    rw [dif_pos hle]; rfl
  have fin_sum_sub : ∀ (N : ℕ) (g : Fin (N + 1) → R),
      (∑ i : Fin N, (g i.succ - g i.castSucc)) = g (Fin.last N) - g 0 := by
    intro N
    induction N with
    | zero => intro g; simp
    | succ N ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      have hcs : (∑ i : Fin N, (g i.castSucc.succ - g i.castSucc.castSucc)) =
          ∑ i : Fin N, (g i.succ.castSucc - g i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [hcs, ih (fun i => g i.castSucc)]
      simp only [Fin.castSucc_zero]
      have h1 : (Fin.last N).succ = Fin.last (N + 1) := rfl
      rw [h1]; ring
  have htelesc : (∑ r : Fin (m + 2),
      (f (prismTuple Φ Ψ x r ∘ r.castSucc.succAbove) -
        f (prismTuple Φ Ψ x r ∘ r.succ.succAbove))) = f (Ψ ∘ x) - f (Φ ∘ x) := by
    let g : Fin (m + 3) → R := fun t =>
      if h : t.1 < m + 2 then f (prismTuple Φ Ψ x ⟨t.1, h⟩ ∘ (⟨t.1, h⟩ : Fin (m + 2)).castSucc.succAbove)
      else f (Φ ∘ x)
    have hstep : ∀ r : Fin (m + 2),
        f (prismTuple Φ Ψ x r ∘ r.castSucc.succAbove) -
          f (prismTuple Φ Ψ x r ∘ r.succ.succAbove) = g r.castSucc - g r.succ := by
      intro r
      have hr : r.castSucc.1 < m + 2 := r.2
      simp only [g, dif_pos hr]
      congr 1
      by_cases hlast' : r.1 < m + 1
      · have hs : r.succ.1 < m + 2 := by simp; omega
        rw [dif_pos hs]
        have hrr : r = (⟨r.1, hlast'⟩ : Fin (m + 1)).castSucc := by ext; rfl
        have hrs : (⟨r.succ.1, hs⟩ : Fin (m + 2)) = (⟨r.1, hlast'⟩ : Fin (m + 1)).succ := by ext; rfl
        conv_lhs => rw [hrr]
        rw [hrs, hdiag ⟨r.1, hlast'⟩]
      · have hreq : r = Fin.last (m + 1) := Fin.ext (by simp; omega)
        have hns : ¬ (r.succ.1 < m + 2) := by simp; omega
        rw [dif_neg hns, hreq, hlast]
    simp_rw [hstep]
    have htel' : (∑ r : Fin (m + 2), (g r.castSucc - g r.succ)) = g 0 - g (Fin.last (m + 2)) := by
      have := fin_sum_sub (m + 2) g
      have hneg := congrArg Neg.neg this
      simp only [← Finset.sum_neg_distrib, neg_sub] at hneg
      exact hneg
    rw [htel']
    simp only [g, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0, hzero]
  rw [htelesc]
  -- Now show the remaining three double sums cancel to 0!
  -- First sum: ∑ i : Fin (m+2), ∑ r : Fin (m+1), (-1)^(i+r) * f (prismTuple Φ Ψ (x ∘ i.succAbove) r)
  -- Split it into i ≤ r and r < i!
  have hfirst :
      (∑ i : Fin (m + 2), ∑ r : Fin (m + 1),
        (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (r : ℕ) * f (prismTuple Φ Ψ (x ∘ i.succAbove) r))) =
      (∑ i : Fin (m + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => i.1 ≤ r.1),
        (-1 : R) ^ (i.1 + r.1) * f (prismTuple Φ Ψ (x ∘ i.succAbove) r)) +
      (∑ i : Fin (m + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.1 < i.1),
        (-1 : R) ^ (i.1 + r.1) * f (prismTuple Φ Ψ (x ∘ i.succAbove) r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (m + 1) => i.1 ≤ r.1)]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_; rw [pow_add, mul_assoc]
    · refine Finset.sum_congr (by ext r; simp [not_le]) fun r _ => ?_; rw [pow_add, mul_assoc]
  rw [hfirst]
  -- Match (i ≤ r) with (i < r' in B1, i.e., r' = r.succ, i' = i.castSucc)
  -- and (r < i) with (r' + 1 < i' in B2, i.e., r' = r.castSucc, i' = i.succ)!
  have hcancel1 :
      (∑ i : Fin (m + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => i.1 ≤ r.1),
        (-1 : R) ^ (i.1 + r.1) * f (prismTuple Φ Ψ (x ∘ i.succAbove) r)) +
      (∑ r : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => i.1 < r.1),
        (-1 : R) ^ (r.1 + i.1) * f (prismTuple Φ Ψ x r ∘ i.succAbove)) = 0 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    have hbij :
        (∑ p ∈ Finset.univ.sigma (fun i : Fin (m + 2) =>
            Finset.univ.filter (fun r : Fin (m + 1) => i.1 ≤ r.1)),
          (-1 : R) ^ (p.1.1 + p.2.1) * f (prismTuple Φ Ψ (x ∘ p.1.succAbove) p.2)) =
        -(∑ q ∈ Finset.univ.sigma (fun r : Fin (m + 2) =>
            Finset.univ.filter (fun i : Fin (m + 3) => i.1 < r.1)),
          (-1 : R) ^ (q.1.1 + q.2.1) * f (prismTuple Φ Ψ x q.1 ∘ q.2.succAbove)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => ⟨p.2.succ, p.1.castSucc⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        simp; omega
      · intro p₁ _ p₂ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg (fun q : (r : Fin (m + 2)) × Fin (m + 3) => q.2.1) h
        dsimp at h1 h2
        exact Sigma.ext (Fin.ext (by simpa using h2))
          (heq_of_eq (Fin.ext (by have := congrArg Fin.val h1; simp at this; omega)))
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        refine ⟨⟨⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
        · exact Sigma.ext (Fin.ext (by simp; omega)) (heq_of_eq (Fin.ext rfl))
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        have htup : prismTuple Φ Ψ (x ∘ p.1.succAbove) p.2 =
            prismTuple Φ Ψ x p.2.succ ∘ p.1.castSucc.succAbove := by
          ext j
          simp only [Function.comp_apply, prismTuple]
          by_cases hj1 : j.1 < p.1.1
          · have hlt : j.castSucc < p.1.castSucc := by change j.1 < p.1.1; exact hj1
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
            rw [dif_pos (by omega), dif_pos (by simp; omega)]
            have hlt2 : (⟨j.1, by omega⟩ : Fin (m + 1)).castSucc < p.1 := by change j.1 < p.1.1; exact hj1
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]; rfl
          · have hle : p.1.castSucc ≤ j.castSucc := by change p.1.1 ≤ j.1; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            by_cases hj2 : j.1 ≤ p.2.1
            · rw [dif_pos hj2, dif_pos (by simp; omega)]
              have hle2 : p.1 ≤ (⟨j.1, by omega⟩ : Fin (m + 1)).castSucc := by change p.1.1 ≤ j.1; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle2]; rfl
            · rw [dif_neg hj2, dif_neg (by simp; omega)]
              have hle2 : p.1 ≤ (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by change p.1.1 ≤ j.1 - 1; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle2]
              congr 1; apply congrArg x; ext; simp; omega
        rw [htup]
        have hexp : p.2.succ.1 + p.1.castSucc.1 = p.1.1 + p.2.1 + 1 := by simp; omega
        rw [hexp, pow_succ]; ring
    rw [hbij, neg_add_cancel]
  have hcancel2 :
      (∑ i : Fin (m + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.1 < i.1),
        (-1 : R) ^ (i.1 + r.1) * f (prismTuple Φ Ψ (x ∘ i.succAbove) r)) +
      (∑ r : Fin (m + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) => r.1 + 1 < i.1),
        (-1 : R) ^ (r.1 + i.1) * f (prismTuple Φ Ψ x r ∘ i.succAbove)) = 0 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    have hbij :
        (∑ p ∈ Finset.univ.sigma (fun i : Fin (m + 2) =>
            Finset.univ.filter (fun r : Fin (m + 1) => r.1 < i.1)),
          (-1 : R) ^ (p.1.1 + p.2.1) * f (prismTuple Φ Ψ (x ∘ p.1.succAbove) p.2)) =
        -(∑ q ∈ Finset.univ.sigma (fun r : Fin (m + 2) =>
            Finset.univ.filter (fun i : Fin (m + 3) => r.1 + 1 < i.1)),
          (-1 : R) ^ (q.1.1 + q.2.1) * f (prismTuple Φ Ψ x q.1 ∘ q.2.succAbove)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => ⟨p.2.castSucc, p.1.succ⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        simp; omega
      · intro p₁ _ p₂ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg (fun q : (r : Fin (m + 2)) × Fin (m + 3) => q.2.1) h
        dsimp at h1 h2
        exact Sigma.ext (Fin.ext (by simp at h2; omega))
          (heq_of_eq (Fin.ext (by have := congrArg Fin.val h1; simpa using this)))
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        refine ⟨⟨⟨q.2.1 - 1, by omega⟩, ⟨q.1.1, by omega⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; exact Nat.lt_pred_of_succ_lt hq
        · exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by simp; omega)))
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        have htup : prismTuple Φ Ψ (x ∘ p.1.succAbove) p.2 =
            prismTuple Φ Ψ x p.2.castSucc ∘ p.1.succ.succAbove := by
          ext j
          simp only [Function.comp_apply, prismTuple]
          by_cases hj1 : j.1 ≤ p.2.1
          · have hlt : j.castSucc < p.1.succ := by change j.1 < p.1.1 + 1; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt, dif_pos hj1, dif_pos (by simp; omega)]
            have hlt2 : (⟨j.1, by omega⟩ : Fin (m + 1)).castSucc < p.1 := by change j.1 < p.1.1; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]; rfl
          · rw [dif_neg hj1]
            by_cases hj2 : j.1 ≤ p.1.1
            · have hlt : j.castSucc < p.1.succ := by change j.1 < p.1.1 + 1; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt, dif_neg (by simp; omega)]
              have hlt2 : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).castSucc < p.1 := by change j.1 - 1 < p.1.1; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]; rfl
            · have hle : p.1.succ ≤ j.castSucc := by change p.1.1 + 1 ≤ j.1; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle, dif_neg (by simp; omega)]
              have hle2 : p.1 ≤ (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by change p.1.1 ≤ j.1 - 1; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle2]
              congr 1; apply congrArg x; ext; simp; omega
        rw [htup]
        have hexp : p.2.castSucc.1 + p.1.succ.1 = p.1.1 + p.2.1 + 1 := by simp; omega
        rw [hexp, pow_succ]; ring
    rw [hbij, neg_add_cancel]
  -- Combine hcancel1 and hcancel2
  linear_combination hcancel1 + hcancel2

/-- Alternatize an ordered raw cochain using a fixed linear order on `X`. -/
def altOfOrdered {X R : Type*} [LinearOrder X] [CommRing R] {k : ℕ}
    (h : RawCochain X R k) : RawCochain X R k :=
  fun x =>
    if Function.Injective x then
      signR (Tuple.sort x) * h (x ∘ Tuple.sort x)
    else 0

lemma strictMono_comp_sort {X : Type*} [LinearOrder X] {m : ℕ} {x : Fin m → X}
    (hx : Function.Injective x) : StrictMono (x ∘ Tuple.sort x) :=
  (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

lemma sort_eq_one_of_strictMono {X : Type*} [LinearOrder X] {m : ℕ} {x : Fin m → X}
    (hx : StrictMono x) : Tuple.sort x = 1 := by
  have h1 : StrictMono (x ∘ Tuple.sort x) := strictMono_comp_sort hx.injective
  have hrange : Set.range (x ∘ Tuple.sort x) = Set.range x := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨Tuple.sort x i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(Tuple.sort x).symm i, by simp⟩
  have hfun : x ∘ Tuple.sort x = x := by
    have hbij : ∀ i : Fin m, (x ∘ Tuple.sort x) i = x i := by
      have hord := StrictMono.range_inj h1 hx
      exact fun i => congrFun (hord.mp hrange) i
    exact funext hbij
  ext i
  exact congrArg Fin.val (hx.injective (congrFun hfun i))

lemma sort_comp_perm {X : Type*} [LinearOrder X] {m : ℕ} {x : Fin m → X}
    (hx : Function.Injective x) (τ : Equiv.Perm (Fin m)) :
    Tuple.sort (x ∘ τ) = τ⁻¹ * Tuple.sort x := by
  have h1 : StrictMono ((x ∘ τ) ∘ Tuple.sort (x ∘ τ)) :=
    strictMono_comp_sort (hx.comp τ.injective)
  have h2 : StrictMono (x ∘ Tuple.sort x) := strictMono_comp_sort hx
  have hrange : Set.range ((x ∘ τ) ∘ Tuple.sort (x ∘ τ)) = Set.range (x ∘ Tuple.sort x) := by
    ext y; simp
  have hfun := (StrictMono.range_inj h1 h2).mp hrange
  ext i
  have hi := congrFun hfun i
  simp only [Function.comp_apply] at hi
  have heq : τ (Tuple.sort (x ∘ τ) i) = Tuple.sort x i := hx hi
  have heq' := congrArg (τ⁻¹ : Equiv.Perm (Fin m)) heq
  simpa using congrArg Fin.val heq'

lemma isAlt_altOfOrdered {X R : Type*} [LinearOrder X] [CommRing R] {k : ℕ}
    (h : RawCochain X R k) : IsAlt (altOfOrdered h) := by
  constructor
  · intro x τ
    by_cases hx : Function.Injective x
    · have hxt : Function.Injective (x ∘ τ) := hx.comp τ.injective
      simp only [altOfOrdered, if_pos hx, if_pos hxt, sort_comp_perm hx τ]
      have hcomp : (x ∘ τ) ∘ (τ⁻¹ * Tuple.sort x : Equiv.Perm (Fin (k + 1))) = x ∘ Tuple.sort x := by
        ext i; simp [Function.comp_apply]
      rw [hcomp, signR_mul, signR_inv, mul_assoc]
    · have hxt : ¬ Function.Injective (x ∘ τ) := by
        intro h; apply hx; intro a b hab
        have h' : τ⁻¹ a = τ⁻¹ b := h (by simpa [Function.comp_apply] using hab)
        exact τ⁻¹.injective h'
      simp [altOfOrdered, hx, hxt]
  · intro x i j hij hxy
    have hnot : ¬ Function.Injective x := fun h => hij (h hxy)
    simp [altOfOrdered, hnot]

lemma altOfOrdered_of_strictMono {X R : Type*} [LinearOrder X] [CommRing R] {k : ℕ}
    (h : RawCochain X R k) {x : Fin (k + 1) → X} (hx : StrictMono x) :
    altOfOrdered h x = h x := by
  simp [altOfOrdered, hx.injective, sort_eq_one_of_strictMono hx, signR_one]

/-- Key prism lemma for alternating cochains: given `Φ, Ψ : X → Y` and an alternating
`(m + 1)`-cocycle `f` on `(Y, B)`, if `(Φ, Ψ)` are locally contiguous into `(𝒰_Y, 𝒰_B)`,
then `Ψ^* f - Φ^* f` is a relative coboundary on `(X, A)`. -/
lemma alt_prism_coboundary {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommRing R] {m : ℕ} (Φ Ψ : X → Y) {A : Set X} {f : RawCochain Y R (m + 1)}
    (hf_alt : IsAlt f)
    (hcont_X : ∀ s : X, ∃ U : Set X, IsOpen U ∧ s ∈ U ∧
      ∀ y : Fin (m + 3) → Y, (∀ i, y i ∈ Φ '' U ∪ Ψ '' U) → coboundary f y = 0)
    (hcont_A : ∀ s ∈ A, ∃ U : Set X, IsOpen U ∧ s ∈ U ∧
      ∀ y : Fin (m + 2) → Y, (∀ i, y i ∈ Φ '' U ∪ Ψ '' U) → f y = 0) :
    IsRelCoboundary A (fun x => f (Ψ ∘ x) - f (Φ ∘ x)) := by
  classical
  letI : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let g : RawCochain X R m := altOfOrdered (rawPrism Φ Ψ f)
  refine ⟨g, isAlt_altOfOrdered _, ?_, ?_⟩
  · -- VanishesNear A g
    intro s hs
    obtain ⟨U, hU, hsU, hU_van⟩ := hcont_A s hs
    refine ⟨U, hU, hsU, fun x hx => ?_⟩
    by_cases hinj : Function.Injective x
    · simp only [g, altOfOrdered, if_pos hinj, rawPrism]
      have hzero : ∑ r : Fin (m + 1), (-1 : R) ^ (r : ℕ) *
          f (prismTuple Φ Ψ (x ∘ Tuple.sort x) r) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hmem : ∀ i : Fin (m + 2), prismTuple Φ Ψ (x ∘ Tuple.sort x) r i ∈ Φ '' U ∪ Ψ '' U := by
          intro i; unfold prismTuple; split_ifs
          · exact Or.inl ⟨_, hx _, rfl⟩
          · exact Or.inr ⟨_, hx _, rfl⟩
        rw [hU_van _ hmem, mul_zero]
      rw [hzero, mul_zero]
    · simp [g, altOfOrdered, hinj]
  · -- VanishesNear Set.univ ((Ψ^* f - Φ^* f) - coboundary g)
    intro s _
    obtain ⟨U, hU, hsU, hU_van⟩ := hcont_X s
    refine ⟨U, hU, hsU, fun x hx => ?_⟩
    have hdiff_alt : IsAlt ((fun x => f (Ψ ∘ x) - f (Φ ∘ x)) - coboundary g) :=
      isAlt_sub (isAlt_sub (isAlt_pullback Ψ hf_alt) (isAlt_pullback Φ hf_alt))
        (isAlt_coboundary (isAlt_altOfOrdered _))
    by_cases hinj : Function.Injective x
    · set σ := Tuple.sort x
      have hsm : StrictMono (x ∘ σ) := strictMono_comp_sort hinj
      have hperm := hdiff_alt.1 x σ
      have hval : ((fun x => f (Ψ ∘ x) - f (Φ ∘ x)) - coboundary g) (x ∘ σ) = 0 := by
        simp only [Pi.sub_apply]
        have hcob : coboundary g (x ∘ σ) = coboundary (rawPrism Φ Ψ f) (x ∘ σ) := by
          unfold coboundary
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact altOfOrdered_of_strictMono _ (hsm.comp (Fin.strictMono_succAbove i))
        rw [hcob]
        have hid := rawPrism_identity Φ Ψ f (x ∘ σ)
        have hpr : rawPrism Φ Ψ (coboundary f) (x ∘ σ) = 0 := by
          unfold rawPrism
          refine Finset.sum_eq_zero fun r _ => ?_
          have hmem : ∀ i : Fin (m + 3), prismTuple Φ Ψ (x ∘ σ) r i ∈ Φ '' U ∪ Ψ '' U := by
            intro i; unfold prismTuple; split_ifs
            · exact Or.inl ⟨_, hx _, rfl⟩
            · exact Or.inr ⟨_, hx _, rfl⟩
          rw [hU_van _ hmem, mul_zero]
        rw [hpr, add_zero] at hid
        change (f (Ψ ∘ (x ∘ σ)) - f (Φ ∘ (x ∘ σ))) - coboundary (rawPrism Φ Ψ f) (x ∘ σ) = 0
        rw [hid, sub_self]
      rw [hval] at hperm
      have hmul := congrArg (fun v => signR σ * v) hperm
      simp only [mul_zero, ← mul_assoc, signR_sq, one_mul] at hmul
      exact hmul.symm
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hxy, hij⟩ := hinj
      exact hdiff_alt.2 x i j hij hxy

/-- Homotopy invariance of relative alternating Alexander–Spanier cohomology on compact pairs. -/
lemma homotopy_invariance {X Y R : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CommRing R] {m : ℕ}
    {A : Set X} (hA : IsClosed A) {B : Set Y}
    (H : Set.Icc (0 : ℝ) 1 × X → Y) (hH : Continuous H)
    (hHB : ∀ t : Set.Icc (0 : ℝ) 1, ∀ a ∈ A, H (t, a) ∈ B)
    {f : RawCochain Y R (m + 1)} (hf : IsRelCocycle B f) :
    IsRelCoboundary A (fun x =>
      f ((fun s => H (⟨1, by norm_num⟩, s)) ∘ x) -
      f ((fun s => H (⟨0, by norm_num⟩, s)) ∘ x)) := by
  classical
  -- Step 1: for each t ∈ [0,1], find ε_t > 0 so that for s₁, s₂ within ε_t of t,
  -- H(s₁, ·) and H(s₂, ·) are locally contiguous on X (for δf) and on A (for f).
  have hcover_X : ∀ t : Set.Icc (0 : ℝ) 1, ∃ ε > (0 : ℝ),
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ s₁ s₂ : Set.Icc (0 : ℝ) 1,
          |((s₁ : ℝ) - (t : ℝ))| < ε → |((s₂ : ℝ) - (t : ℝ))| < ε →
          ∀ y : Fin (m + 3) → Y,
            (∀ i, y i ∈ (fun u => H (s₁, u)) '' U ∪ (fun u => H (s₂, u)) '' U) →
            coboundary f y = 0 := by
    intro t
    have hpt : ∀ x : X, ∃ (ε : ℝ) (_ : 0 < ε) (U : Set X), IsOpen U ∧ x ∈ U ∧
        ∃ V : Set Y, IsOpen V ∧
          (∀ s : Set.Icc (0 : ℝ) 1, |((s : ℝ) - (t : ℝ))| < ε → ∀ u ∈ U, H (s, u) ∈ V) ∧
          (∀ y : Fin (m + 3) → Y, (∀ i, y i ∈ V) → coboundary f y = 0) := by
      intro x
      obtain ⟨V, hV, hmem, hvan⟩ := hf.2.2 (H (t, x)) trivial
      obtain ⟨I, U, hI, hU, htI, hxU, hsub⟩ :=
        isOpen_prod_iff.mp (hV.preimage hH) t x hmem
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI t htI
      refine ⟨ε, hε, U, hU, hxU, V, hV, fun s hs u hu => hsub ⟨hball (Metric.mem_ball.mpr ?_), hu⟩, hvan⟩
      rw [Subtype.dist_eq, Real.dist_eq]; exact hs
    choose ε hε U hU hxU V hV hmap hvan using hpt
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne ε, (Finset.lt_inf'_iff hSne).mpr fun x _ => hε x, fun x => ?_⟩
      obtain ⟨x₀, hx₀S, hxU₀⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
      refine ⟨U x₀, hU x₀, hxU₀, fun s₁ s₂ hs₁ hs₂ y hy => hvan x₀ y fun i => ?_⟩
      rcases hy i with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
      · rw [← heq]; exact hmap x₀ s₁ (lt_of_lt_of_le hs₁ (Finset.inf'_le ε hx₀S)) u hu
      · rw [← heq]; exact hmap x₀ s₂ (lt_of_lt_of_le hs₂ (Finset.inf'_le ε hx₀S)) u hu
    · refine ⟨1, zero_lt_one, fun x => ?_⟩
      exfalso
      obtain ⟨x₀, hx₀S, _⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
      exact hSne ⟨x₀, hx₀S⟩
  have hcover_A : ∀ t : Set.Icc (0 : ℝ) 1, ∃ ε > (0 : ℝ),
      ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ s₁ s₂ : Set.Icc (0 : ℝ) 1,
          |((s₁ : ℝ) - (t : ℝ))| < ε → |((s₂ : ℝ) - (t : ℝ))| < ε →
          ∀ y : Fin (m + 2) → Y,
            (∀ i, y i ∈ (fun u => H (s₁, u)) '' U ∪ (fun u => H (s₂, u)) '' U) →
            f y = 0 := by
    intro t
    have hpt : ∀ x : A, ∃ (ε : ℝ) (_ : 0 < ε) (U : Set X), IsOpen U ∧ (x : X) ∈ U ∧
        ∃ V : Set Y, IsOpen V ∧
          (∀ s : Set.Icc (0 : ℝ) 1, |((s : ℝ) - (t : ℝ))| < ε → ∀ u ∈ U, H (s, u) ∈ V) ∧
          (∀ y : Fin (m + 2) → Y, (∀ i, y i ∈ V) → f y = 0) := by
      intro x
      obtain ⟨V, hV, hmem, hvan⟩ := hf.2.1 (H (t, x.1)) (hHB t x.1 x.2)
      obtain ⟨I, U, hI, hU, htI, hxU, hsub⟩ :=
        isOpen_prod_iff.mp (hV.preimage hH) t x.1 hmem
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI t htI
      refine ⟨ε, hε, U, hU, hxU, V, hV, fun s hs u hu => hsub ⟨hball (Metric.mem_ball.mpr ?_), hu⟩, hvan⟩
      rw [Subtype.dist_eq, Real.dist_eq]; exact hs
    choose ε hε U hU hxU V hV hmap hvan using hpt
    obtain ⟨S, hS⟩ := hA.isCompact.elim_finite_subcover U hU
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne ε, (Finset.lt_inf'_iff hSne).mpr fun x _ => hε x, fun x hx => ?_⟩
      obtain ⟨x₀, hx₀S, hxU₀⟩ := Set.mem_iUnion₂.mp (hS hx)
      refine ⟨U x₀, hU x₀, hxU₀, fun s₁ s₂ hs₁ hs₂ y hy => hvan x₀ y fun i => ?_⟩
      rcases hy i with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
      · rw [← heq]; exact hmap x₀ s₁ (lt_of_lt_of_le hs₁ (Finset.inf'_le ε hx₀S)) u hu
      · rw [← heq]; exact hmap x₀ s₂ (lt_of_lt_of_le hs₂ (Finset.inf'_le ε hx₀S)) u hu
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      exfalso
      obtain ⟨x₀, hx₀S, _⟩ := Set.mem_iUnion₂.mp (hS hx)
      exact hSne ⟨x₀, hx₀S⟩
  -- Combine into a Lebesgue number δ > 0 on [0, 1]
  have hboth : ∀ t : Set.Icc (0 : ℝ) 1, ∃ ε > (0 : ℝ),
      (∀ s₁ s₂ : Set.Icc (0 : ℝ) 1,
        |((s₁ : ℝ) - (t : ℝ))| < ε → |((s₂ : ℝ) - (t : ℝ))| < ε →
        IsRelCoboundary A (fun x =>
          f ((fun u => H (s₂, u)) ∘ x) - f ((fun u => H (s₁, u)) ∘ x))) := by
    intro t
    obtain ⟨ε₁, hε₁, hX⟩ := hcover_X t
    obtain ⟨ε₂, hε₂, hA'⟩ := hcover_A t
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s₁ s₂ hs₁ hs₂ => ?_⟩
    exact alt_prism_coboundary (fun u => H (s₁, u)) (fun u => H (s₂, u)) hf.1
      (fun x => by
        obtain ⟨U, hU, hxU, h⟩ := hX x
        exact ⟨U, hU, hxU, h s₁ s₂ (lt_of_lt_of_le hs₁ (min_le_left _ _))
          (lt_of_lt_of_le hs₂ (min_le_left _ _))⟩)
      (fun x hx => by
        obtain ⟨U, hU, hxU, h⟩ := hA' x hx
        exact ⟨U, hU, hxU, h s₁ s₂ (lt_of_lt_of_le hs₁ (min_le_right _ _))
          (lt_of_lt_of_le hs₂ (min_le_right _ _))⟩)
  choose ε hε hstep using hboth
  -- Compactness of [0, 1] gives a finite cover by balls of radius ε t / 2, hence a uniform N
  have hball_cover : ∀ t : Set.Icc (0 : ℝ) 1, t ∈ Metric.ball t (ε t / 2) :=
    fun t => Metric.mem_ball_self (half_pos (hε t))
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t (ε t / 2))
    (fun t => Metric.isOpen_ball)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, hball_cover t⟩)
  have hTne : T.Nonempty := by
    obtain ⟨t₀, ht₀, _⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ ⟨0, by norm_num⟩))
    exact ⟨t₀, ht₀⟩
  let δ : ℝ := T.inf' hTne (fun t => ε t / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hTne).mpr fun t _ => half_pos (hε t)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ]
  let pt : Fin (N + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(i : ℝ) / N, by
      constructor
      · positivity
      · rw [div_le_one (by exact_mod_cast hNpos)]
        exact_mod_cast Nat.le_of_lt_succ i.2⟩
  have hstep_i : ∀ i : Fin N,
      IsRelCoboundary A (fun x =>
        f ((fun u => H (pt i.succ, u)) ∘ x) - f ((fun u => H (pt i.castSucc, u)) ∘ x)) := by
    intro i
    obtain ⟨t₀, ht₀T, ht₀_mem⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (pt i.castSucc)))
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht₀_mem
    have hδle : δ ≤ ε t₀ / 2 := Finset.inf'_le (fun t => ε t / 2) ht₀T
    have hinv : (1 : ℝ) / N < δ := by
      rw [div_lt_iff₀ (by exact_mod_cast hNpos)]
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    have h1 : |((pt i.castSucc : ℝ) - (t₀ : ℝ))| < ε t₀ := by linarith [hε t₀]
    have hdiff : (pt i.succ : ℝ) - (pt i.castSucc : ℝ) = 1 / N := by
      simp [pt, Nat.cast_add, add_div]
    have h2 : |((pt i.succ : ℝ) - (t₀ : ℝ))| < ε t₀ := by
      have htri : |((pt i.succ : ℝ) - (t₀ : ℝ))| ≤
          |((pt i.succ : ℝ) - (pt i.castSucc : ℝ))| + |((pt i.castSucc : ℝ) - (t₀ : ℝ))| := by
        simpa [sub_add_sub_cancel] using abs_add_le ((pt i.succ : ℝ) - (pt i.castSucc : ℝ))
          ((pt i.castSucc : ℝ) - (t₀ : ℝ))
      rw [hdiff, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)] at htri
      linarith
    exact hstep t₀ (pt i.castSucc) (pt i.succ) h1 h2
  have hsum := isRelCoboundary_sum Finset.univ
    (fun i : Fin N => fun x =>
      f ((fun u => H (pt i.succ, u)) ∘ x) - f ((fun u => H (pt i.castSucc, u)) ∘ x))
    (fun i _ => hstep_i i)
  have htel : (∑ i : Fin N, fun x : Fin (m + 2) → X =>
      f ((fun u => H (pt i.succ, u)) ∘ x) - f ((fun u => H (pt i.castSucc, u)) ∘ x)) =
      fun x =>
        f ((fun u => H (⟨1, by norm_num⟩, u)) ∘ x) -
        f ((fun u => H (⟨0, by norm_num⟩, u)) ∘ x) := by
    ext x
    rw [Finset.sum_apply]
    have fin_sum_sub : ∀ (K : ℕ) (g : Fin (K + 1) → R),
        (∑ i : Fin K, (g i.succ - g i.castSucc)) = g (Fin.last K) - g 0 := by
      intro K
      induction K with
      | zero => intro g; simp
      | succ K ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hcs : (∑ i : Fin K, (g i.castSucc.succ - g i.castSucc.castSucc)) =
            ∑ i : Fin K, (g i.succ.castSucc - g i.castSucc.castSucc) :=
          Finset.sum_congr rfl fun i _ => rfl
        rw [hcs, ih (fun i => g i.castSucc)]
        simp only [Fin.castSucc_zero]
        have h1 : (Fin.last K).succ = Fin.last (K + 1) := rfl
        rw [h1]; ring
    have ht := fin_sum_sub N (fun i : Fin (N + 1) => f ((fun u => H (pt i, u)) ∘ x))
    rw [ht]
    have hpt0 : pt 0 = ⟨0, by norm_num⟩ := by ext; simp [pt]
    have hptN : pt (Fin.last N) = ⟨1, by norm_num⟩ := by
      ext; simp [pt, div_self (by exact_mod_cast hNpos.ne' : (N : ℝ) ≠ 0)]
    rw [hpt0, hptN]
  rwa [htel] at hsum

/-! ## Section 2: Sperner Cocycle and Kuhn Triangulation Non-Triviality -/

/-- Purely linear barycentric difference coordinates on `ℝ^(m+1)` summing to `0`. -/
def linCoord {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin (m + 2)) : ℝ :=
  if h0 : i.1 = 0 then -v 0
  else if hlast : i.1 = m + 1 then v (Fin.last m)
  else v ⟨i.1 - 1, by omega⟩ - v ⟨i.1, by omega⟩

lemma linCoord_smul {m : ℕ} (c : ℝ) (v : Fin (m + 1) → ℝ) (i : Fin (m + 2)) :
    linCoord (c • v) i = c * linCoord v i := by
  unfold linCoord
  split_ifs <;> simp <;> ring

lemma continuous_linCoord {m : ℕ} (i : Fin (m + 2)) :
    Continuous (fun v : Fin (m + 1) → ℝ => linCoord v i) := by
  unfold linCoord
  split_ifs
  · exact (continuous_apply _).neg
  · exact continuous_apply _
  · exact (continuous_apply _).sub (continuous_apply _)

lemma sum_linCoord {m : ℕ} (v : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 2), linCoord v i = 0 := by
  have h1 : ∀ k : ℕ, (hk : k ≤ m + 1) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => i.1 ≤ k), linCoord v i) =
      if h : k < m + 1 then -v ⟨k, h⟩ else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hf : Finset.univ.filter (fun i : Fin (m + 2) => i.1 ≤ 0) = {0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]
        omega
      rw [hf, Finset.sum_singleton]
      simp [linCoord]
    | succ k ih =>
      intro hk
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin (m + 2) => i.1 ≤ k))
          ({⟨k + 1, by omega⟩} : Finset (Fin (m + 2))) := by
        simp [Finset.disjoint_singleton_right]
      have hunion : Finset.univ.filter (fun i : Fin (m + 2) => i.1 ≤ k + 1) =
          Finset.univ.filter (fun i : Fin (m + 2) => i.1 ≤ k) ∪ {⟨k + 1, by omega⟩} := by
        ext i; simp [Fin.ext_iff]; omega
      rw [hunion, Finset.sum_union hdisj, ih (by omega), Finset.sum_singleton,
        dif_pos (show k < m + 1 by omega)]
      by_cases hlt : k + 1 < m + 1
      · rw [dif_pos hlt]
        unfold linCoord
        rw [dif_neg (by simp), dif_neg (by simp; omega)]
        simp only [Nat.add_sub_cancel]
        ring
      · rw [dif_neg hlt]
        have heq : k + 1 = m + 1 := by omega
        unfold linCoord
        rw [dif_neg (by simp), dif_pos heq]
        have hk' : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
        rw [hk']; ring
  have hall : Finset.univ.filter (fun i : Fin (m + 2) => i.1 ≤ m + 1) = Finset.univ := by
    ext i; simp; omega
  have := h1 (m + 1) le_rfl
  rw [hall, dif_neg (lt_irrefl _)] at this
  exact this

lemma linCoord_eq_zero_iff {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (∀ i : Fin (m + 2), linCoord v i = 0) ↔ v = 0 := by
  constructor
  · intro h
    ext j
    have hrec : ∀ k (hk : k < m + 1), v ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := h 0
        simp [linCoord] at h0
        exact h0
      | succ k ih =>
        intro hk
        have hk' := h ⟨k + 1, by omega⟩
        unfold linCoord at hk'
        rw [dif_neg (by simp), dif_neg (by simp; omega)] at hk'
        simp only [Nat.add_sub_cancel] at hk'
        have hp := ih (by omega)
        linarith
    exact hrec j.1 j.2
  · rintro rfl i
    unfold linCoord
    split_ifs <;> simp

lemma exists_linCoord_pos_of_ne {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : v ≠ 0) :
    ∃ i : Fin (m + 2), 0 < linCoord v i := by
  by_contra h
  push Not at h
  have hall0 : ∀ i : Fin (m + 2), linCoord v i = 0 := by
    intro i
    have hsum := sum_linCoord v
    by_contra hne
    have hlt : linCoord v i < 0 := lt_of_le_of_ne (h i) hne
    have hsum_neg : ∑ j : Fin (m + 2), linCoord v j < 0 := by
      have := Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hlt⟩
      simpa using this
    linarith
  exact hv ((linCoord_eq_zero_iff v).mp hall0)

lemma exists_linCoord_neg_of_ne {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : v ≠ 0) :
    ∃ i : Fin (m + 2), linCoord v i < 0 := by
  obtain ⟨i, hi⟩ := exists_linCoord_pos_of_ne (v := -v) (neg_ne_zero.mpr hv)
  refine ⟨i, ?_⟩
  have hneg : linCoord (-v) i = -linCoord v i := by
    have := linCoord_smul (-1 : ℝ) v i
    simpa using this
  linarith

def spernerLabel {m : ℕ} (y₀ x : Fin (m + 1) → ℝ) : Fin (m + 2) :=
  if h : ∃ i : Fin (m + 2), 0 < linCoord (x - y₀) i then Classical.choose h else 0

lemma spernerLabel_pos {m : ℕ} {y₀ x : Fin (m + 1) → ℝ} (h : x ≠ y₀) :
    0 < linCoord (x - y₀) (spernerLabel y₀ x) := by
  have hex := exists_linCoord_pos_of_ne (sub_ne_zero.mpr h)
  simp only [spernerLabel, dif_pos hex]
  exact Classical.choose_spec hex

def spernerCocycle {m : ℕ} (R : Type*) [CommRing R] (y₀ : Fin (m + 1) → ℝ) :
    RawCochain (Fin (m + 1) → ℝ) R (m + 1) :=
  fun x =>
    if h : Function.Bijective (spernerLabel y₀ ∘ x) then
      signR (Equiv.ofBijective (spernerLabel y₀ ∘ x) h)
    else 0

lemma isAlt_spernerCocycle {m : ℕ} (R : Type*) [CommRing R] (y₀ : Fin (m + 1) → ℝ) :
    IsAlt (spernerCocycle R y₀) := by
  constructor
  · intro x σ
    by_cases h : Function.Bijective (spernerLabel y₀ ∘ x)
    · have hσ : Function.Bijective (spernerLabel y₀ ∘ (x ∘ σ)) := by
        simpa [Function.comp_assoc] using h.comp σ.bijective
      simp only [spernerCocycle, dif_pos h, dif_pos hσ]
      have heq : Equiv.ofBijective (spernerLabel y₀ ∘ (x ∘ σ)) hσ =
          Equiv.ofBijective (spernerLabel y₀ ∘ x) h * σ := by
        ext i; rfl
      rw [heq, signR_mul, mul_comm]
    · have hσ : ¬ Function.Bijective (spernerLabel y₀ ∘ (x ∘ σ)) := by
        intro h1
        apply h
        have := h1.comp σ.symm.bijective
        simpa [Function.comp_assoc] using this
      simp only [spernerCocycle, dif_neg h, dif_neg hσ, mul_zero]
  · intro x i j hij hxy
    have hnot : ¬ Function.Bijective (spernerLabel y₀ ∘ x) := by
      intro h
      exact hij (h.1 (by simp [Function.comp_apply, hxy]))
    simp only [spernerCocycle, dif_neg hnot]

lemma coboundary_spernerCocycle {m : ℕ} (R : Type*) [CommRing R] (y₀ : Fin (m + 1) → ℝ) :
    coboundary (spernerCocycle R y₀) = 0 := by
  ext x
  -- By pigeonhole, spernerLabel y₀ ∘ x : Fin (m + 3) → Fin (m + 2) is not injective
  have hnotinj : ¬ Function.Injective (spernerLabel y₀ ∘ x) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨a, b, hlab, hab⟩ := hnotinj
  -- Same cancellation as in isAlt_coboundary!
  wlog hlt : a < b generalizing a b
  · exact this b a hlab.symm (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
  obtain ⟨ρ₁, hρ₁_sgn, hρ₁⟩ := succAbove_swap_eq_left a b hlt
  have hzero_other : ∀ i : Fin (m + 3), i ≠ a → i ≠ b →
      spernerCocycle R y₀ (x ∘ i.succAbove) = 0 := by
    intro i hia hib
    have hmem : ∀ y : Fin (m + 3), y ≠ i → ∃ r : Fin (m + 2), i.succAbove r = y := by
      intro y hy
      by_cases hylt : y < i
      · refine ⟨⟨y.1, by omega⟩, ?_⟩
        rw [Fin.succAbove_of_castSucc_lt i ⟨y.1, by omega⟩ (by change y.1 < i.1; exact hylt)]
        ext; rfl
      · refine ⟨⟨y.1 - 1, by omega⟩, ?_⟩
        have hle : i ≤ (⟨y.1 - 1, by omega⟩ : Fin (m + 2)).castSucc := by
          change i.1 ≤ y.1 - 1; have : y.1 ≠ i.1 := fun h => hy (Fin.ext h); omega
        rw [Fin.succAbove_of_le_castSucc i ⟨y.1 - 1, by omega⟩ hle]
        ext; dsimp; have : y.1 ≠ i.1 := fun h => hy (Fin.ext h); omega
    obtain ⟨ra, hra⟩ := hmem a hia.symm
    obtain ⟨rb, hrb⟩ := hmem b hib.symm
    have hnb : ¬ Function.Bijective (spernerLabel y₀ ∘ (x ∘ i.succAbove)) := by
      intro hb
      have hrab : ra = rb := hb.1 (by simp only [Function.comp_apply, hra, hrb]; exact hlab)
      exact hab (by rw [← hra, ← hrb, hrab])
    simp only [spernerCocycle, dif_neg hnb]
  unfold coboundary
  simp only [Pi.zero_apply]
  rw [Finset.sum_eq_add a b hab
    (fun i _ h => by rw [hzero_other i h.1 h.2, mul_zero])
    (fun h => (h (Finset.mem_univ a)).elim)
    (fun h => (h (Finset.mem_univ b)).elim)]
  have hcomp_lab : (spernerLabel y₀ ∘ x) ∘ Equiv.swap a b = spernerLabel y₀ ∘ x := by
    ext i
    by_cases h1 : i = a
    · subst h1
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      exact congrArg Fin.val hlab.symm
    · by_cases h2 : i = b
      · subst h2
        simp only [Function.comp_apply, Equiv.swap_apply_right]
        exact congrArg Fin.val hlab
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hlink : spernerLabel y₀ ∘ (x ∘ a.succAbove) = (spernerLabel y₀ ∘ (x ∘ b.succAbove)) ∘ ρ₁ := by
    calc spernerLabel y₀ ∘ (x ∘ a.succAbove)
        = ((spernerLabel y₀ ∘ x) ∘ Equiv.swap a b) ∘ a.succAbove := by rw [hcomp_lab]; rfl
      _ = (spernerLabel y₀ ∘ x) ∘ (Equiv.swap a b ∘ a.succAbove) := rfl
      _ = (spernerLabel y₀ ∘ x) ∘ (b.succAbove ∘ ρ₁) := by rw [hρ₁]
      _ = (spernerLabel y₀ ∘ (x ∘ b.succAbove)) ∘ ρ₁ := rfl
  have hval_eq : spernerCocycle R y₀ (x ∘ a.succAbove) =
      signR (R := R) ρ₁ * spernerCocycle R y₀ (x ∘ b.succAbove) := by
    by_cases h : Function.Bijective (spernerLabel y₀ ∘ (x ∘ b.succAbove))
    · have ha : Function.Bijective (spernerLabel y₀ ∘ (x ∘ a.succAbove)) := by
        rw [hlink]; exact h.comp ρ₁.bijective
      simp only [spernerCocycle, dif_pos h, dif_pos ha]
      have heq : Equiv.ofBijective (spernerLabel y₀ ∘ (x ∘ a.succAbove)) ha =
          Equiv.ofBijective (spernerLabel y₀ ∘ (x ∘ b.succAbove)) h * ρ₁ := by
        ext r
        exact congrArg Fin.val (congrFun hlink r)
      rw [heq, signR_mul, mul_comm]
    · have ha : ¬ Function.Bijective (spernerLabel y₀ ∘ (x ∘ a.succAbove)) := by
        intro h1; apply h
        rw [hlink] at h1
        have := h1.comp ρ₁.symm.bijective
        simpa [Function.comp_assoc] using this
      simp only [spernerCocycle, dif_neg h, dif_neg ha, mul_zero]
  rw [hval_eq, signR_cast, hρ₁_sgn]
  push_cast
  have hexp : (a : ℕ) + (b.1 - a.1 - 1) + 1 = b.1 := by omega
  calc (-1 : R) ^ a.1 * ((-1 : R) ^ (b.1 - a.1 - 1) * spernerCocycle R y₀ (x ∘ b.succAbove)) +
        (-1 : R) ^ b.1 * spernerCocycle R y₀ (x ∘ b.succAbove)
      = (-1 : R) ^ (a.1 + (b.1 - a.1 - 1)) * spernerCocycle R y₀ (x ∘ b.succAbove) +
        (-1 : R) ^ (a.1 + (b.1 - a.1 - 1) + 1) * spernerCocycle R y₀ (x ∘ b.succAbove) := by
        rw [pow_add, hexp]; ring
    _ = 0 := by rw [pow_succ]; ring

lemma isRelCocycle_spernerCocycle {m : ℕ} (R : Type*) [CommRing R] (y₀ : Fin (m + 1) → ℝ) :
    IsRelCocycle {y₀}ᶜ (spernerCocycle R y₀) := by
  refine ⟨isAlt_spernerCocycle R y₀, ?_, ?_⟩
  · intro s hs
    obtain ⟨i₀, hi₀⟩ := exists_linCoord_neg_of_ne (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs))
    refine ⟨{z | linCoord (z - y₀) i₀ < 0},
      isOpen_lt ((continuous_linCoord i₀).comp (continuous_id.sub continuous_const)) continuous_const,
      hi₀, fun x hx => ?_⟩
    have hnb : ¬ Function.Bijective (spernerLabel y₀ ∘ x) := by
      intro hbij
      obtain ⟨r, hr⟩ := hbij.2 i₀
      have hne : x r ≠ y₀ := by
        intro heq
        have hxr : linCoord (x r - y₀) i₀ < 0 := hx r
        rw [heq, sub_self] at hxr
        have h0 : linCoord (0 : Fin (m + 1) → ℝ) i₀ = 0 := (linCoord_eq_zero_iff 0).mpr rfl i₀
        linarith
      have hpos := spernerLabel_pos hne
      rw [show spernerLabel y₀ (x r) = i₀ from hr] at hpos
      have hxr : linCoord (x r - y₀) i₀ < 0 := hx r
      linarith
    simp only [spernerCocycle, dif_neg hnb]
  · rw [coboundary_spernerCocycle]; exact vanishesNear_zero Set.univ

/-! ### Kuhn Triangulation and Stokes' Theorem on Cubes -/

def kuhnVert {m : ℕ} (a : Fin (m + 1) → ℤ) (π : Equiv.Perm (Fin (m + 1)))
    (r : Fin (m + 2)) : Fin (m + 1) → ℤ :=
  fun j => a j + if (π.symm j).1 < r.1 then 1 else 0

def gridBary {m : ℕ} : Fin (m + 1) → ℝ :=
  fun j => ((m + 1 - j.1 : ℕ) : ℝ) / (m + 2 : ℝ)

def gridPt {m : ℕ} (y₀ : Fin (m + 1) → ℝ) (h : ℝ) (a : Fin (m + 1) → ℤ) : Fin (m + 1) → ℝ :=
  fun j => y₀ j + h * ((a j : ℝ) - gridBary j)

lemma linCoord_gridPt {m : ℕ} (y₀ : Fin (m + 1) → ℝ) (h : ℝ) (a : Fin (m + 1) → ℤ)
    (i : Fin (m + 2)) :
    linCoord (gridPt y₀ h a - y₀) i =
      h * (if h0 : i.1 = 0 then ((m + 1 : ℕ) : ℝ) / (m + 2 : ℝ) - (a 0 : ℝ)
        else if hlast : i.1 = m + 1 then (a (Fin.last m) : ℝ) - 1 / (m + 2 : ℝ)
        else ((a ⟨i.1 - 1, by omega⟩ : ℝ) - (a ⟨i.1, by omega⟩ : ℝ)) - 1 / (m + 2 : ℝ)) := by
  have hsub : gridPt y₀ h a - y₀ = h • (fun j => (a j : ℝ) - gridBary j) := by
    ext j; simp [gridPt]
  rw [hsub, linCoord_smul]
  congr 1
  unfold linCoord gridBary
  split_ifs with h0 hlast
  · simp
  · simp [show m + 1 - m = 1 by omega]
  · have hd : ((m + 1 - (i.1 - 1) : ℕ) : ℝ) - ((m + 1 - i.1 : ℕ) : ℝ) = 1 := by
      have : (m + 1 - (i.1 - 1) : ℕ) = (m + 1 - i.1 : ℕ) + 1 := by omega
      rw [this]; push_cast; ring
    have hdiv : ((m + 1 - (i.1 - 1) : ℕ) : ℝ) / (m + 2 : ℝ) -
        ((m + 1 - i.1 : ℕ) : ℝ) / (m + 2 : ℝ) = 1 / (m + 2 : ℝ) := by
      rw [← sub_div, hd]
    linarith

lemma linCoord_gridPt_pos_iff {m : ℕ} {y₀ : Fin (m + 1) → ℝ} {h : ℝ} (hh : 0 < h)
    (a : Fin (m + 1) → ℤ) (i : Fin (m + 2)) :
    0 < linCoord (gridPt y₀ h a - y₀) i ↔
      if h0 : i.1 = 0 then a 0 ≤ 0
      else if hlast : i.1 = m + 1 then 1 ≤ a (Fin.last m)
      else a ⟨i.1, by omega⟩ + 1 ≤ a ⟨i.1 - 1, by omega⟩ := by
  rw [linCoord_gridPt, mul_pos_iff_of_pos_left hh]
  have hmpos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  split_ifs with h0 hlast
  · constructor
    · intro hlt
      have h1 : (a 0 : ℝ) < 1 := by
        have : ((m + 1 : ℕ) : ℝ) / (m + 2 : ℝ) < 1 := by
          rw [div_lt_one hmpos]; push_cast; linarith
        linarith
      have h2 : a 0 < 1 := by exact_mod_cast h1
      omega
    · intro hle
      have h1 : (a 0 : ℝ) ≤ 0 := by exact_mod_cast hle
      have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m + 2 : ℝ) := by positivity
      linarith
  · constructor
    · intro hlt
      have h1 : (0 : ℝ) < (a (Fin.last m) : ℝ) := by
        have : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
        linarith
      have h2 : (0 : ℤ) < a (Fin.last m) := by exact_mod_cast h1
      omega
    · intro hle
      have h1 : (1 : ℝ) ≤ (a (Fin.last m) : ℝ) := by exact_mod_cast hle
      have h2 : 1 / (m + 2 : ℝ) < 1 := by
        rw [div_lt_one hmpos]; linarith
      linarith
  · constructor
    · intro hlt
      have h1 : (0 : ℝ) < (a ⟨i.1 - 1, by omega⟩ : ℝ) - (a ⟨i.1, by omega⟩ : ℝ) := by
        have : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
        linarith
      have h2 : a ⟨i.1, by omega⟩ < a ⟨i.1 - 1, by omega⟩ := by exact_mod_cast (sub_pos.mp h1)
      omega
    · intro hle
      have h1 : (1 : ℝ) ≤ (a ⟨i.1 - 1, by omega⟩ : ℝ) - (a ⟨i.1, by omega⟩ : ℝ) := by
        have : (a ⟨i.1, by omega⟩ : ℝ) + 1 ≤ (a ⟨i.1 - 1, by omega⟩ : ℝ) := by exact_mod_cast hle
        linarith
      have h2 : 1 / (m + 2 : ℝ) < 1 := by
        rw [div_lt_one hmpos]; linarith
      linarith

/-- Only `(a = 0, π = 1)` has nonzero Sperner cocycle, and its value is `1`. -/
lemma spernerCocycle_kuhn {m : ℕ} (R : Type*) [CommRing R] {y₀ : Fin (m + 1) → ℝ}
    {h : ℝ} (hh : 0 < h) (a : Fin (m + 1) → ℤ) (π : Equiv.Perm (Fin (m + 1))) :
    spernerCocycle R y₀ (gridPt y₀ h ∘ kuhnVert a π) =
      if a = 0 ∧ π = 1 then 1 else 0 := by
  by_cases h01 : a = 0 ∧ π = 1
  · rcases h01 with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    have hlab : spernerLabel y₀ ∘ (gridPt y₀ h ∘ kuhnVert (0 : Fin (m + 1) → ℤ) 1) = id := by
      ext r
      simp only [Function.comp_apply, id_eq]
      -- At r, kuhnVert 0 1 r j = if j.1 < r.1 then 1 else 0
      -- Show ONLY i = r satisfies 0 < linCoord (gridPt ... - y₀) i
      have h1s : (1 : Equiv.Perm (Fin (m + 1))).symm = 1 := rfl
      have hpos_r : 0 < linCoord (gridPt y₀ h (kuhnVert 0 1 r) - y₀) r := by
        rw [linCoord_gridPt_pos_iff hh]
        split_ifs with hr0 hrlast
        · simp [kuhnVert, hr0]
        · simp only [kuhnVert, Pi.zero_apply, h1s, Equiv.Perm.coe_one, id_eq,
            Fin.val_last, zero_add, hrlast, Nat.lt_succ_self, ↓reduceIte, le_refl]
        · simp only [kuhnVert, Pi.zero_apply, h1s, Equiv.Perm.coe_one, id_eq, zero_add]
          split_ifs <;> omega
      have hne : gridPt y₀ h (kuhnVert 0 1 r) ≠ y₀ := by
        intro heq
        rw [heq, sub_self] at hpos_r
        have := (linCoord_eq_zero_iff (0 : Fin (m + 1) → ℝ)).mpr rfl r
        linarith
      have hspec := spernerLabel_pos hne
      rw [linCoord_gridPt_pos_iff hh] at hspec
      set i := spernerLabel y₀ (gridPt y₀ h (kuhnVert 0 1 r))
      show i.1 = r.1
      split_ifs at hspec with hi0 hilast
      · simp only [kuhnVert, Pi.zero_apply, h1s, Equiv.Perm.coe_one, id_eq,
          Fin.val_zero, zero_add] at hspec
        by_contra hne'
        have hlt : (0 : ℕ) < r.1 := by omega
        rw [if_pos hlt] at hspec
        omega
      · simp only [kuhnVert, Pi.zero_apply, h1s, Equiv.Perm.coe_one, id_eq,
          Fin.val_last, zero_add] at hspec
        by_contra hne'
        have hnot : ¬ (m < r.1) := by omega
        rw [if_neg hnot] at hspec
        omega
      · simp only [kuhnVert, Pi.zero_apply, h1s, Equiv.Perm.coe_one, id_eq,
          zero_add] at hspec
        by_contra hne'
        by_cases hlt : i.1 < r.1
        · have h1 : i.1 - 1 < r.1 := by omega
          rw [if_pos hlt, if_pos h1] at hspec
          omega
        · have h2 : ¬ (i.1 - 1 < r.1) := by omega
          rw [if_neg hlt, if_neg h2] at hspec
          omega
    have hbij : Function.Bijective (spernerLabel y₀ ∘ (gridPt y₀ h ∘ kuhnVert 0 1)) := by
      rw [hlab]; exact Function.bijective_id
    simp only [spernerCocycle, dif_pos hbij]
    have heq : Equiv.ofBijective (spernerLabel y₀ ∘ (gridPt y₀ h ∘ kuhnVert 0 1)) hbij = 1 := by
      ext r; exact congrArg Fin.val (congrFun hlab r)
    rw [heq, signR_one]
  · rw [if_neg h01]
    suffices hnb : ¬ Function.Bijective (spernerLabel y₀ ∘ (gridPt y₀ h ∘ kuhnVert a π)) by
      simp only [spernerCocycle, dif_neg hnb]
    intro hbij
    -- Every label i ∈ Fin (m + 2) is achieved at some r_i
    have hach : ∀ i : Fin (m + 2), ∃ r : Fin (m + 2),
        0 < linCoord (gridPt y₀ h (kuhnVert a π r) - y₀) i := by
      intro i
      obtain ⟨r, hr⟩ := hbij.2 i
      have hne : gridPt y₀ h (kuhnVert a π r) ≠ y₀ := by
        intro heq
        -- gridPt y₀ h v = y₀ iff v = gridBary, impossible since v is integer and gridBary 0 = (m+1)/(m+2) ∉ ℤ!
        have h0 := congrFun heq 0
        simp only [gridPt, gridBary, Fin.val_zero, Nat.sub_zero, add_eq_left] at h0
        rcases mul_eq_zero.mp h0 with hhz | hdiff
        · linarith
        · have h1 : (kuhnVert a π r 0 : ℝ) = ((m + 1 : ℕ) : ℝ) / (m + 2 : ℝ) := by linarith
          have hmpos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
          have hlt1 : (kuhnVert a π r 0 : ℝ) < 1 := by
            rw [h1, div_lt_one hmpos]; push_cast; linarith
          have hgt0 : (0 : ℝ) < (kuhnVert a π r 0 : ℝ) := by rw [h1]; positivity
          have hlt1' : kuhnVert a π r 0 < 1 := by exact_mod_cast hlt1
          have hgt0' : 0 < kuhnVert a π r 0 := by exact_mod_cast hgt0
          omega
      have hpos := spernerLabel_pos hne
      rw [show spernerLabel y₀ (gridPt y₀ h (kuhnVert a π r)) = i from hr] at hpos
      exact ⟨r, hpos⟩
    -- Extract a 0 ≤ 0, 0 ≤ a (Fin.last m), and a j ≤ a (j - 1)
    have ha0 : a 0 ≤ 0 := by
      obtain ⟨r, hr⟩ := hach 0
      rw [linCoord_gridPt_pos_iff hh] at hr
      simp only [Fin.val_zero, ↓reduceDIte, kuhnVert] at hr
      split_ifs at hr <;> omega
    have halast : 0 ≤ a (Fin.last m) := by
      obtain ⟨r, hr⟩ := hach (Fin.last (m + 1))
      rw [linCoord_gridPt_pos_iff hh] at hr
      simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, kuhnVert] at hr
      split_ifs at hr <;> omega
    have hadec : ∀ j : ℕ, (hj : j + 1 < m + 1) → a ⟨j + 1, hj⟩ ≤ a ⟨j, by omega⟩ := by
      intro j hj
      obtain ⟨r, hr⟩ := hach ⟨j + 1, by omega⟩
      rw [linCoord_gridPt_pos_iff hh] at hr
      rw [dif_neg (by simp), dif_neg (by simp; omega)] at hr
      simp only [Nat.add_sub_cancel, kuhnVert] at hr
      split_ifs at hr <;> omega
    have ha_chain : ∀ j : ℕ, (hj : j < m + 1) → a ⟨j, hj⟩ = 0 := by
      have hle0 : ∀ j (hj : j < m + 1), a ⟨j, hj⟩ ≤ 0 := by
        intro j
        induction j with
        | zero => intro _; exact ha0
        | succ j ih => intro hj; exact (hadec j hj).trans (ih (by omega))
      have hge0 : ∀ d (hd : d ≤ m), 0 ≤ a ⟨m - d, by omega⟩ := by
        intro d
        induction d with
        | zero => intro _; simpa [Fin.last] using halast
        | succ d ih =>
          intro hd
          have h1 := hadec (m - (d + 1)) (by omega)
          have h2 : (⟨m - (d + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m - d, by omega⟩ := by
            ext; dsimp; omega
          rw [h2] at h1
          exact (ih (by omega)).trans h1
      intro j hj
      have h1 := hle0 j hj
      have h2 := hge0 (m - j) (by omega)
      have heq : (⟨m - (m - j), by omega⟩ : Fin (m + 1)) = ⟨j, hj⟩ := by ext; dsimp; omega
      rw [heq] at h2
      omega
    have ha_zero : a = 0 := by ext j; exact ha_chain j.1 j.2
    subst ha_zero
    -- Now show π = 1: for each j + 1 < m + 1, achieving label j + 1 forces π.symm j < π.symm (j + 1)
    have hπ_mono : ∀ j : ℕ, (hj : j + 1 < m + 1) →
        (π.symm ⟨j, by omega⟩).1 < (π.symm ⟨j + 1, hj⟩).1 := by
      intro j hj
      obtain ⟨r, hr⟩ := hach ⟨j + 1, by omega⟩
      rw [linCoord_gridPt_pos_iff hh] at hr
      rw [dif_neg (by simp), dif_neg (by simp; omega)] at hr
      simp only [Nat.add_sub_cancel, kuhnVert, Pi.zero_apply, zero_add] at hr
      by_cases h1 : (π.symm ⟨j, by omega⟩).1 < r.1
      · by_cases h2 : (π.symm ⟨j + 1, hj⟩).1 < r.1
        · simp [h1, h2] at hr
        · omega
      · by_cases h2 : (π.symm ⟨j + 1, hj⟩).1 < r.1
        · simp [h1, h2] at hr
        · simp [h1, h2] at hr
    have hπ_strict : StrictMono π.symm := by
      intro u v huv
      have hrec : ∀ d (hd : u.1 + d < m + 1), d > 0 →
          (π.symm u).1 < (π.symm ⟨u.1 + d, hd⟩).1 := by
        intro d
        induction d with
        | zero => intro _ h0; omega
        | succ d ih =>
          intro hd _
          by_cases hd0 : d = 0
          · subst hd0
            simpa using hπ_mono u.1 hd
          · exact lt_trans (ih (by omega) (by omega)) (hπ_mono (u.1 + d) hd)
      have hres := hrec (v.1 - u.1) (by omega) (by omega)
      have hv : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
      rw [hv] at hres
      exact hres
    have hπ_symm_one : π.symm = 1 := by
      have hsm := sort_eq_one_of_strictMono hπ_strict
      -- A strictly monotone bijection Fin (m+1) → Fin (m+1) is the identity
      have hind : ∀ k (hk : k < m + 1), (π.symm ⟨k, hk⟩).1 = k := by
        -- Upper bound: k ≤ (π.symm k) by induction from 0; lower bound from m down to 0
        have hge : ∀ k (hk : k < m + 1), k ≤ (π.symm ⟨k, hk⟩).1 := by
          intro k
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have := hπ_mono k hk
            have := ih (by omega)
            omega
        have hle : ∀ d (hd : d ≤ m), (π.symm ⟨m - d, by omega⟩).1 ≤ m - d := by
          intro d
          induction d with
          | zero => intro _; have := (π.symm ⟨m - 0, by omega⟩).2; omega
          | succ d ih =>
            intro hd
            have h1 := hπ_mono (m - (d + 1)) (by omega)
            have h2 : (⟨m - (d + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m - d, by omega⟩ := by
              ext; dsimp; omega
            rw [h2] at h1
            have := ih (by omega)
            omega
        intro k hk
        have h1 := hge k hk
        have h2 := hle (m - k) (by omega)
        have heq : (⟨m - (m - k), by omega⟩ : Fin (m + 1)) = ⟨k, hk⟩ := by ext; dsimp; omega
        rw [heq] at h2
        omega
      ext j; exact hind j.1 j.2
    have hπ_one : π = 1 := by
      ext j
      have h1 := congrArg (fun e : Equiv.Perm (Fin (m + 1)) => e.symm j) hπ_symm_one
      exact congrArg Fin.val h1
    exact h01 ⟨rfl, hπ_one⟩

/-- Left cyclic shift on `Fin (m + 1)`: `i ↦ (i + 1) mod (m + 1)`. -/
def cycleLeft (m : ℕ) : Equiv.Perm (Fin (m + 1)) :=
  moveDown (0 : Fin (m + 1)) (Fin.last m)

lemma signR_cycleLeft {R : Type*} [CommRing R] (m : ℕ) :
    signR (R := R) (cycleLeft m) = (-1 : R) ^ m := by
  have h := signR_moveDown (R := R) (0 : Fin (m + 1)) (Fin.last m) (Fin.zero_le _)
  simpa [cycleLeft] using h

lemma cycleLeft_apply {m : ℕ} (r : Fin (m + 1)) :
    (cycleLeft m r).1 = if r.1 < m then r.1 + 1 else 0 := by
  unfold cycleLeft moveDown
  have hgen : ∀ d (hd : d < m + 1) (r : Fin (m + 1)),
      (((List.range d).foldl
        (fun s t =>
          if h : 0 + t + 1 < m + 1 then
            s * Equiv.swap (⟨0 + t, by omega⟩ : Fin (m + 1)) ⟨0 + t + 1, h⟩
          else s) 1) r).1 =
        if r.1 < d then r.1 + 1 else if r.1 = d then 0 else r.1 := by
    intro d
    induction d with
    | zero =>
      intro _ r
      simp only [List.range_zero, List.foldl_nil, Equiv.Perm.coe_one, id_eq]
      split_ifs <;> omega
    | succ d ih =>
      intro hd r
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        dif_pos (show 0 + d + 1 < m + 1 by omega)]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih (by omega)]
      by_cases h1 : r = ⟨0 + d, by omega⟩
      · rw [h1, Equiv.swap_apply_left]; dsimp; split_ifs <;> omega
      · by_cases h2 : r = ⟨0 + d + 1, by omega⟩
        · rw [h2, Equiv.swap_apply_right]; dsimp; split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : r.1 ≠ d := fun h => h1 (Fin.ext (by simp [h]))
          have h2' : r.1 ≠ d + 1 := fun h => h2 (Fin.ext (by simp [h]))
          split_ifs <;> omega
  have h := hgen m (Nat.lt_succ_self m) r
  have hle : r.1 ≤ m := Nat.le_of_lt_succ r.2
  have hfold_eq :
      ((List.range ((Fin.last m).1 - (0 : Fin (m + 1)).1)).foldl
        (fun s t =>
          if h : (0 : Fin (m + 1)).1 + t + 1 < m + 1 then
            s * Equiv.swap (⟨(0 : Fin (m + 1)).1 + t, by omega⟩ : Fin (m + 1))
              ⟨(0 : Fin (m + 1)).1 + t + 1, h⟩
          else s) 1) =
      ((List.range m).foldl
        (fun s t =>
          if h : 0 + t + 1 < m + 1 then
            s * Equiv.swap (⟨0 + t, by omega⟩ : Fin (m + 1)) ⟨0 + t + 1, h⟩
          else s) 1) := by
    rfl
  rw [hfold_eq, h]
  split_ifs <;> omega

/-- Grid Stokes' Theorem: for any alternating `m`-cochain `g` on the grid box `[-K, K-1]^(m+1)`
that vanishes on all boundary faces (`a j = -K` or `a j = K`), the signed Kuhn sum of `δ g` is `0`. -/
lemma kuhn_stokes {m : ℕ} {R : Type*} [CommRing R] (K : ℕ) (_hK : 1 ≤ K)
    (g : RawCochain (Fin (m + 1) → ℤ) R m) (_hg_alt : IsAlt g)
    (hg_bdry : ∀ (x : Fin (m + 1) → (Fin (m + 1) → ℤ)),
      (∀ s t c, |x s c - x t c| ≤ 1) →
      (∀ s c, -(K : ℤ) ≤ x s c ∧ x s c ≤ (K : ℤ)) →
      (∃ j : Fin (m + 1), (∀ r, x r j = (K : ℤ)) ∨ (∀ r, x r j = -(K : ℤ))) → g x = 0) :
    let Box : Finset (Fin (m + 1) → ℤ) :=
      Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Ico (-(K : ℤ)) (K : ℤ))
    ∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)),
      signR (R := R) π * coboundary g (kuhnVert a π) = 0 := by
  intro Box
  unfold coboundary
  simp only [Finset.mul_sum]
  -- Swap sum over r : Fin (m + 2) to the outside!
  have hswap_sum :
      (∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)), ∑ r : Fin (m + 2),
        signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) =
      (∑ r : Fin (m + 2), ∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)),
        signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) := by
    calc (∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)), ∑ r : Fin (m + 2),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove)))
        = ∑ a ∈ Box, ∑ r : Fin (m + 2), ∑ π : Equiv.Perm (Fin (m + 1)),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin (m + 2), ∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove)) :=
          Finset.sum_comm
  rw [hswap_sum]
  -- Split r into {0, last} and interior {0 < r < m + 1}
  have hinterior : ∀ r : Fin (m + 2), r ≠ 0 → r ≠ Fin.last (m + 1) →
      ∀ a ∈ Box,
        (∑ π : Equiv.Perm (Fin (m + 1)),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) = 0 := by
    intro r hr0 hrlast a _
    have hr1 : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
    have hr2 : r.1 < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ r.2) (fun h => hrlast (Fin.ext h))
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨r.1 - 1, by omega⟩ ⟨r.1, hr2⟩
    have hτne : (⟨r.1 - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨r.1, hr2⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hinv : ∀ π : Equiv.Perm (Fin (m + 1)),
        kuhnVert a (π * τ) ∘ r.succAbove = kuhnVert a π ∘ r.succAbove := by
      intro π; ext s j
      simp only [Function.comp_apply, kuhnVert]
      congr 1
      have hne_r : (r.succAbove s).1 ≠ r.1 := fun h => (Fin.succAbove_ne r s) (Fin.ext h)
      have hsymm : (π * τ).symm j = τ (π.symm j) := by
        change (τ⁻¹ * π⁻¹) j = τ (π.symm j)
        simp [τ]
      rw [hsymm]
      by_cases h1 : π.symm j = ⟨r.1 - 1, by omega⟩
      · rw [h1, Equiv.swap_apply_left]; dsimp
        split_ifs <;> omega
      · by_cases h2 : π.symm j = ⟨r.1, hr2⟩
        · rw [h2, Equiv.swap_apply_right]; dsimp
          split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsplit_inv :
        (∑ π : Equiv.Perm (Fin (m + 1)),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) =
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
            (π ⟨r.1 - 1, by omega⟩).1 < (π ⟨r.1, hr2⟩).1),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) +
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
            (π ⟨r.1, hr2⟩).1 < (π ⟨r.1 - 1, by omega⟩).1),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun π : Equiv.Perm (Fin (m + 1)) => (π ⟨r.1 - 1, by omega⟩).1 < (π ⟨r.1, hr2⟩).1)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hne : (π ⟨r.1 - 1, by omega⟩).1 ≠ (π ⟨r.1, hr2⟩).1 := fun h =>
        hτne (π.injective (Fin.ext h))
      omega
    rw [hsplit_inv]
    have hbij_pair :
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
            (π ⟨r.1 - 1, by omega⟩).1 < (π ⟨r.1, hr2⟩).1),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) =
        -(∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
            (π ⟨r.1, hr2⟩).1 < (π ⟨r.1 - 1, by omega⟩).1),
          signR (R := R) π * ((-1 : R) ^ r.1 * g (kuhnVert a π ∘ r.succAbove))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun π _ => π * τ) ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [τ, Equiv.Perm.coe_mul, hπ]
      · intro π₁ _ π₂ _ h; exact mul_right_cancel h
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        refine ⟨π * τ, ?_, by simp [mul_assoc, τ]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [τ, Equiv.Perm.coe_mul, hπ]
      · intro π _
        rw [hinv π, signR_mul, signR_swap hτne]; ring
    rw [hbij_pair, neg_add_cancel]
  -- Now only r = 0 and r = Fin.last (m + 1) remain!
  have hne0l : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add (0 : Fin (m + 2)) (Fin.last (m + 1)) hne0l
    (fun r _ hr => Finset.sum_eq_zero fun a ha => hinterior r hr.1 hr.2 a ha)
    (fun h => (h (Finset.mem_univ _)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)]
  -- Pair (a, π) at r = 0 with (a + e_{π 0}, π * cycleLeft m) at r = last!
  -- First discard boundary terms where a (π 0) = K - 1 (at r = 0) or a (π (last m)) = -K (at r = last)
  rw [← Finset.sum_product', ← Finset.sum_product']
  let P₀ := (Box ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1))))).filter
    (fun p => p.1 (p.2 0) < (K : ℤ) - 1)
  let P₁ := (Box ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1))))).filter
    (fun p => -(K : ℤ) < p.1 (p.2 (Fin.last m)))
  have hfilt0 :
      (∑ p ∈ Box ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))),
        signR (R := R) p.2 * ((-1 : R) ^ (0 : Fin (m + 2)).1 *
          g (kuhnVert p.1 p.2 ∘ (0 : Fin (m + 2)).succAbove))) =
      ∑ p ∈ P₀, signR (R := R) p.2 * g (kuhnVert p.1 p.2 ∘ (0 : Fin (m + 2)).succAbove) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : (Fin (m + 1) → ℤ) × Equiv.Perm (Fin (m + 1)) =>
      p.1 (p.2 0) < (K : ℤ) - 1)]
    have hrest : ∑ p ∈ (Box ×ˢ Finset.univ).filter
        (fun p : (Fin (m + 1) → ℤ) × Equiv.Perm (Fin (m + 1)) => ¬ p.1 (p.2 0) < (K : ℤ) - 1),
        signR (R := R) p.2 * ((-1 : R) ^ (0 : Fin (m + 2)).1 *
          g (kuhnVert p.1 p.2 ∘ (0 : Fin (m + 2)).succAbove)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_product, Box, Fintype.mem_piFinset,
        Finset.mem_Ico, Finset.mem_univ, and_true, not_lt] at hp
      have heq : p.1 (p.2 0) = (K : ℤ) - 1 := by
        have := hp.1 (p.2 0); omega
      have hgz : g (kuhnVert p.1 p.2 ∘ (0 : Fin (m + 2)).succAbove) = 0 := by
        apply hg_bdry
        · intro s t c
          simp only [Function.comp_apply, kuhnVert]
          rw [abs_le]
          split_ifs <;> constructor <;> omega
        · intro s c
          have hc := hp.1 c
          simp only [Function.comp_apply, kuhnVert]
          split_ifs <;> omega
        · refine ⟨p.2 0, Or.inl fun s => ?_⟩
          simp only [Function.comp_apply, kuhnVert, Fin.succAbove_zero, Equiv.symm_apply_apply,
            Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, heq]
          ring
      rw [hgz, mul_zero, mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun p _ => by simp
  have hfilt1 :
      (∑ p ∈ Box ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))),
        signR (R := R) p.2 * ((-1 : R) ^ (Fin.last (m + 1)).1 *
          g (kuhnVert p.1 p.2 ∘ (Fin.last (m + 1)).succAbove))) =
      ∑ p ∈ P₁, signR (R := R) p.2 * ((-1 : R) ^ (m + 1) *
        g (kuhnVert p.1 p.2 ∘ (Fin.last (m + 1)).succAbove)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : (Fin (m + 1) → ℤ) × Equiv.Perm (Fin (m + 1)) =>
      -(K : ℤ) < p.1 (p.2 (Fin.last m)))]
    have hrest : ∑ p ∈ (Box ×ˢ Finset.univ).filter
        (fun p : (Fin (m + 1) → ℤ) × Equiv.Perm (Fin (m + 1)) => ¬ -(K : ℤ) < p.1 (p.2 (Fin.last m))),
        signR (R := R) p.2 * ((-1 : R) ^ (Fin.last (m + 1)).1 *
          g (kuhnVert p.1 p.2 ∘ (Fin.last (m + 1)).succAbove)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_product, Box, Fintype.mem_piFinset,
        Finset.mem_Ico, Finset.mem_univ, and_true, not_lt] at hp
      have heq : p.1 (p.2 (Fin.last m)) = -(K : ℤ) := by
        have := hp.1 (p.2 (Fin.last m)); omega
      have hgz : g (kuhnVert p.1 p.2 ∘ (Fin.last (m + 1)).succAbove) = 0 := by
        apply hg_bdry
        · intro s t c
          simp only [Function.comp_apply, kuhnVert]
          rw [abs_le]
          split_ifs <;> constructor <;> omega
        · intro s c
          have hc := hp.1 c
          simp only [Function.comp_apply, kuhnVert]
          split_ifs <;> omega
        · refine ⟨p.2 (Fin.last m), Or.inr fun s => ?_⟩
          simp only [Function.comp_apply, kuhnVert, Fin.succAbove_last, Equiv.symm_apply_apply,
            Fin.val_last, Fin.val_castSucc, heq]
          have hnot : ¬ (m < s.1) := by omega
          simp [hnot]
      rw [hgz, mul_zero, mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [hfilt0, hfilt1]
  have hbij_faces :
      (∑ p ∈ P₀, signR (R := R) p.2 * g (kuhnVert p.1 p.2 ∘ (0 : Fin (m + 2)).succAbove)) =
      -(∑ q ∈ P₁, signR (R := R) q.2 * ((-1 : R) ^ (m + 1) *
        g (kuhnVert q.1 q.2 ∘ (Fin.last (m + 1)).succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ =>
      (Function.update p.1 (p.2 0) (p.1 (p.2 0) + 1), p.2 * cycleLeft m)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P₀, P₁, Finset.mem_filter, Finset.mem_product, Box, Fintype.mem_piFinset,
        Finset.mem_Ico, Finset.mem_univ, and_true] at hp ⊢
      have hcl : (p.2 * cycleLeft m) (Fin.last m) = p.2 0 := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        congr 1; ext; rw [cycleLeft_apply]; simp
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = p.2 0
        · subst hj; rw [Function.update_self]; have := hp.1 (p.2 0); omega
        · rw [Function.update_of_ne hj]; exact hp.1 j
      · rw [hcl, Function.update_self]; have := hp.1 (p.2 0); omega
    · intro p₁ _ p₂ _ h
      have hπ : p₁.2 = p₂.2 := mul_right_cancel (Prod.mk.inj h).2
      have ha : p₁.1 = p₂.1 := by
        have hupd := (Prod.mk.inj h).1
        rw [hπ] at hupd
        ext j
        by_cases hj : j = p₂.2 0
        · subst hj
          have := congrFun hupd (p₂.2 0)
          simp only [Function.update_self] at this
          omega
        · have := congrFun hupd j
          simpa only [Function.update_of_ne hj] using this
      exact Prod.ext ha hπ
    · intro q hq
      simp only [P₀, P₁, Finset.mem_filter, Finset.mem_product, Box, Fintype.mem_piFinset,
        Finset.mem_Ico, Finset.mem_univ, and_true] at hq
      let π₀ := q.2 * (cycleLeft m)⁻¹
      have hπ0 : π₀ 0 = q.2 (Fin.last m) := by
        simp only [π₀, Equiv.Perm.coe_mul, Function.comp_apply]
        congr 1
        apply (cycleLeft m).injective
        change (cycleLeft m) ((cycleLeft m).symm 0) = (cycleLeft m) (Fin.last m)
        rw [Equiv.apply_symm_apply]
        ext; rw [cycleLeft_apply]; simp
      refine ⟨(Function.update q.1 (q.2 (Fin.last m)) (q.1 (q.2 (Fin.last m)) - 1), π₀), ?_, ?_⟩
      · simp only [P₀, Finset.mem_filter, Finset.mem_product, Box, Fintype.mem_piFinset,
          Finset.mem_Ico, Finset.mem_univ, and_true]
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = q.2 (Fin.last m)
          · subst hj; rw [Function.update_self]; have := hq.1 (q.2 (Fin.last m)); omega
          · rw [Function.update_of_ne hj]; exact hq.1 j
        · rw [hπ0, Function.update_self]; have := hq.1 (q.2 (Fin.last m)); omega
      · apply Prod.ext
        · dsimp
          rw [hπ0]
          ext j
          by_cases hj : j = q.2 (Fin.last m)
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        · simp [π₀, mul_assoc]
    · intro p _
      have hface : kuhnVert p.1 p.2 ∘ (0 : Fin (m + 2)).succAbove =
          kuhnVert (Function.update p.1 (p.2 0) (p.1 (p.2 0) + 1)) (p.2 * cycleLeft m) ∘
            (Fin.last (m + 1)).succAbove := by
        ext s j
        simp only [Function.comp_apply, kuhnVert, Fin.succAbove_zero, Fin.succAbove_last,
          Fin.val_succ, Fin.val_castSucc]
        have hsymm : (p.2 * cycleLeft m).symm j = (cycleLeft m).symm (p.2.symm j) := rfl
        rw [hsymm]
        by_cases hj : j = p.2 0
        · subst hj
          rw [Function.update_self, Equiv.symm_apply_apply]
          have hcl_inv : (cycleLeft m).symm 0 = Fin.last m := by
            apply (cycleLeft m).injective
            rw [Equiv.apply_symm_apply]
            ext; rw [cycleLeft_apply]; simp
          rw [hcl_inv]
          simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_last]
          have hnot : ¬ (m < s.1) := by omega
          simp [hnot]
        · rw [Function.update_of_ne hj]
          have hne0 : p.2.symm j ≠ 0 := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
          have hpos : 0 < (p.2.symm j).1 := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
          have hcl_inv : ((cycleLeft m).symm (p.2.symm j)).1 = (p.2.symm j).1 - 1 := by
            set t := (cycleLeft m).symm (p.2.symm j)
            have ht := congrArg Fin.val (Equiv.apply_symm_apply (cycleLeft m) (p.2.symm j))
            rw [cycleLeft_apply] at ht
            split_ifs at ht <;> omega
          rw [hcl_inv]
          congr 1
          split_ifs <;> omega
      rw [hface, signR_mul, signR_cycleLeft, pow_succ]
      have hsq : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc signR (R := R) p.2 *
            g (kuhnVert (Function.update p.1 (p.2 0) (p.1 (p.2 0) + 1)) (p.2 * cycleLeft m) ∘
              (Fin.last (m + 1)).succAbove)
          = signR (R := R) p.2 * ((-1 : R) ^ m * (-1 : R) ^ m) *
            g (kuhnVert (Function.update p.1 (p.2 0) (p.1 (p.2 0) + 1)) (p.2 * cycleLeft m) ∘
              (Fin.last (m + 1)).succAbove) := by rw [hsq, mul_one]
        _ = -(signR (R := R) p.2 * (-1 : R) ^ m * ((-1 : R) ^ m * -1 *
            g (kuhnVert (Function.update p.1 (p.2 0) (p.1 (p.2 0) + 1)) (p.2 * cycleLeft m) ∘
              (Fin.last (m + 1)).succAbove))) := by ring
  rw [hbij_faces, neg_add_cancel]

/-- On any nontrivial ring `R` (e.g. `ZMod p` for prime `p`) and any cube `Q = y₀ + [-r, r]^(m+1)`
(`r > 0`), the restriction of `spernerCocycle R y₀` to `(Q, ∂Q)` is NOT a relative coboundary! -/
theorem sperner_not_coboundary {m : ℕ} (R : Type*) [CommRing R] [Nontrivial R]
    (y₀ : Fin (m + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    let Q : Set (Fin (m + 1) → ℝ) := {x | ∀ j, |x j - y₀ j| ≤ r}
    let dQ : Set Q := {x | ∃ j, |x.1 j - y₀ j| = r}
    ¬ IsRelCoboundary dQ (fun x : Fin (m + 2) → Q => spernerCocycle R y₀ (fun i => (x i).1)) := by
  intro Q dQ hcob
  obtain ⟨g, hg_alt, hg_bdry, hg_eq⟩ := hcob
  -- Note: Q is compact (product of closed intervals)
  have hQ_eq : Q = Set.univ.pi (fun j => Set.Icc (y₀ j - r) (y₀ j + r)) := by
    ext x
    simp only [Q, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> intro h j <;> have := h j <;> constructor <;> linarith
  have hQ_comp : IsCompact Q := by rw [hQ_eq]; exact isCompact_univ_pi fun _ => isCompact_Icc
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ_comp
  -- Obtain uniform Lebesgue numbers ε₁ (on Q for u - δg = 0) and ε₂ (on dQ for g = 0)
  have hleb_Q : ∃ ε > (0 : ℝ), ∀ x : Fin (m + 2) → Q,
      (∀ i j, ∀ c, |(x i).1 c - (x j).1 c| < ε) →
      spernerCocycle R y₀ (fun i => (x i).1) = coboundary g x := by
    have hpt : ∀ s : Q, ∃ δ > (0 : ℝ),
        ∀ x : Fin (m + 2) → Q, (∀ i, dist (x i) s < δ) →
          spernerCocycle R y₀ (fun i => (x i).1) = coboundary g x := by
      intro s
      obtain ⟨U, hU, hsU, hvan⟩ := hg_eq s trivial
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU s hsU
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have h0 := hvan x (fun i => hball (hx i))
      simp only [Pi.sub_apply] at h0
      exact sub_eq_zero.mp h0
    choose δ hδ hvan using hpt
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
      (fun s : Q => Metric.ball s (δ s / 2)) (fun _ => Metric.isOpen_ball)
      (fun s _ => Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (half_pos (hδ s))⟩)
    have hSne : S.Nonempty := by
      have hy0 : y₀ ∈ Q := fun j => by simp [hr.le]
      obtain ⟨s₀, hs₀, _⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ ⟨y₀, hy0⟩))
      exact ⟨s₀, hs₀⟩
    refine ⟨S.inf' hSne (fun s => δ s / 2),
      (Finset.lt_inf'_iff hSne).mpr fun s _ => half_pos (hδ s), fun x hx => ?_⟩
    obtain ⟨s₀, hs₀S, hmem₀⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (x 0)))
    apply hvan s₀ x
    intro i
    have hdist0 : dist (x i) (x 0) < S.inf' hSne (fun s => δ s / 2) := by
      rw [Subtype.dist_eq, dist_pi_lt_iff ((Finset.lt_inf'_iff hSne).mpr fun s _ => half_pos (hδ s))]
      intro c; rw [Real.dist_eq]; exact hx i 0 c
    have hle : S.inf' hSne (fun s => δ s / 2) ≤ δ s₀ / 2 := Finset.inf'_le (fun s => δ s / 2) hs₀S
    have hmem0' : dist (x 0) s₀ < δ s₀ / 2 := Metric.mem_ball.mp hmem₀
    calc dist (x i) s₀ ≤ dist (x i) (x 0) + dist (x 0) s₀ := dist_triangle _ _ _
      _ < δ s₀ / 2 + δ s₀ / 2 := by linarith
      _ = δ s₀ := add_halves _
  have hleb_dQ : ∃ ε > (0 : ℝ), ∀ x : Fin (m + 1) → Q,
      (∃ s ∈ dQ, ∀ i c, |(x i).1 c - s.1 c| < ε) → g x = 0 := by
    have hdQ_closed : IsClosed dQ := by
      have : dQ = ⋃ j : Fin (m + 1), {x : Q | |x.1 j - y₀ j| = r} := by
        ext x; simp [dQ]
      rw [this]
      exact isClosed_iUnion_of_finite fun j =>
        isClosed_eq (((continuous_apply j).comp continuous_subtype_val).sub continuous_const).abs
          continuous_const
    have hpt : ∀ s : dQ, ∃ δ > (0 : ℝ),
        ∀ x : Fin (m + 1) → Q, (∀ i, dist (x i) s.1 < δ) → g x = 0 := by
      intro s
      obtain ⟨U, hU, hsU, hvan⟩ := hg_bdry s.1 s.2
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU s.1 hsU
      exact ⟨δ, hδ, fun x hx => hvan x (fun i => hball (hx i))⟩
    choose δ hδ hvan using hpt
    obtain ⟨S, hS⟩ := hdQ_closed.isCompact.elim_finite_subcover
      (fun s : dQ => Metric.ball s.1 (δ s / 2)) (fun _ => Metric.isOpen_ball)
      (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ ⟨s, hs⟩))⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne (fun s => δ s / 2),
        (Finset.lt_inf'_iff hSne).mpr fun s _ => half_pos (hδ s), fun x ⟨s, hs, hx⟩ => ?_⟩
      obtain ⟨s₀, hs₀S, hmem₀⟩ := Set.mem_iUnion₂.mp (hS hs)
      apply hvan s₀ x
      intro i
      have hdist : dist (x i) s < S.inf' hSne (fun s => δ s / 2) := by
        rw [Subtype.dist_eq, dist_pi_lt_iff ((Finset.lt_inf'_iff hSne).mpr fun s _ => half_pos (hδ s))]
        intro c; rw [Real.dist_eq]; exact hx i c
      have hle : S.inf' hSne (fun s => δ s / 2) ≤ δ s₀ / 2 := Finset.inf'_le (fun s => δ s / 2) hs₀S
      have hmem0' : dist s s₀.1 < δ s₀ / 2 := Metric.mem_ball.mp hmem₀
      calc dist (x i) s₀.1 ≤ dist (x i) s + dist s s₀.1 := dist_triangle _ _ _
        _ < δ s₀ / 2 + δ s₀ / 2 := by linarith
        _ = δ s₀ := add_halves _
    · refine ⟨1, zero_lt_one, fun _ ⟨s, hs, _⟩ => ?_⟩
      exfalso
      obtain ⟨s₀, hs₀S, _⟩ := Set.mem_iUnion₂.mp (hS hs)
      exact hSne ⟨s₀, hs₀S⟩
  obtain ⟨ε₁, hε₁, hQ_van⟩ := hleb_Q
  obtain ⟨ε₂, hε₂, hdQ_van⟩ := hleb_dQ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  -- Pick K ≥ 2 large enough that h = r / K < ε / 3, and apply gridPt shifted onto Q via radial clamping!
  -- Even simpler: map a ∈ [-K, K]^(m+1) into Q by affine rescaling per coordinate so a j = ±K lands EXACTLY on y₀ j ± r!
  -- Wait: gridPt y₀ h a j = y₀ j + h * (a j - gridBary j) has range [y₀ j - h*(K + gridBary j), y₀ j + h*(K - gridBary j)]!
  -- Notice if we pick h = r / (K + 1), then ALL grid points a ∈ [-K, K]^(m+1) are in Q, and boundary faces have
  -- |gridPt y₀ h a j - y₀ j| ≥ r - 2*h, which is within 2*h < ε₂ of ∂Q!!
  -- YES!! If 2*h < ε₂/2 and h < ε₂/2, then EVERY face on a j = ±K is within 3*h < ε₂ of a point s ∈ ∂Q!!
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (4 * r / ε)
  set K' := max K 2
  have hK'2 : 2 ≤ K' := le_max_right K 2
  have hK'1 : 1 ≤ K' := by omega
  let h : ℝ := r / (K' + 1 : ℝ)
  have hh : 0 < h := by positivity
  have h4h : 4 * h < ε := by
    have hKpos : (0 : ℝ) < (K' + 1 : ℝ) := by positivity
    have hKgt : 4 * r / ε < (K' + 1 : ℝ) := by
      have : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_left K 2
      linarith
    have h1 := (div_lt_iff₀ hε).mp hKgt
    change 4 * (r / (K' + 1 : ℝ)) < ε
    rw [mul_div_assoc', div_lt_iff₀ hKpos]
    linarith
  have hgridBary_mem : ∀ j : Fin (m + 1), 0 < gridBary j ∧ gridBary j < 1 := by
    intro j
    unfold gridBary
    have hmpos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    have hnum : (0 : ℝ) < ((m + 1 - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨div_pos hnum hmpos, ?_⟩
    rw [div_lt_one hmpos]
    have : m + 1 - j.1 ≤ m + 1 := Nat.sub_le _ _
    have hcast : ((m + 1 - j.1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast this
    linarith
  have hgrid_in_Q : ∀ a : Fin (m + 1) → ℤ, (∀ j, -(K' : ℤ) ≤ a j ∧ a j ≤ (K' : ℤ)) →
      gridPt y₀ h a ∈ Q := by
    intro a ha j
    simp only [gridPt, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    have hbj := hgridBary_mem j
    have haj1 : -(K' : ℝ) ≤ (a j : ℝ) := by exact_mod_cast (ha j).1
    have haj2 : (a j : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (ha j).2
    have habs : |(a j : ℝ) - gridBary j| ≤ (K' + 1 : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    calc h * |(a j : ℝ) - gridBary j| ≤ h * (K' + 1 : ℝ) := mul_le_mul_of_nonneg_left habs hh.le
      _ = r := by dsimp [h]; field_simp
  -- Project any integer grid point into Q (clamping coordinates outside [-K', K'])
  let clamp (z : ℤ) : ℤ := max (-(K' : ℤ)) (min (K' : ℤ) z)
  have hclamp_mem : ∀ a : Fin (m + 1) → ℤ, gridPt y₀ h (fun j => clamp (a j)) ∈ Q :=
    fun a => hgrid_in_Q _ (fun j => ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩)
  let φ : (Fin (m + 1) → ℤ) → Q := fun a => ⟨gridPt y₀ h (fun j => clamp (a j)), hclamp_mem a⟩
  let g_grid : RawCochain (Fin (m + 1) → ℤ) R m := fun x => g (φ ∘ x)
  have hg_grid_alt : IsAlt g_grid := isAlt_pullback φ hg_alt
  have hclamp_id : ∀ z : ℤ, -(K' : ℤ) ≤ z → z ≤ (K' : ℤ) → clamp z = z := by
    intro z h1 h2; simp [clamp, min_eq_right h2, max_eq_right h1]
  have hstokes := kuhn_stokes (R := R) K' hK'1 g_grid hg_grid_alt (by
    intro x hdiff hbox ⟨j₀, hj₀⟩
    apply hdQ_van (φ ∘ x)
    -- Construct a boundary point s ∈ dQ near φ (x 0): replace coord j₀ by y₀ j₀ ± r!
    rcases hj₀ with hpos | hneg
    · let s_pt : Fin (m + 1) → ℝ := Function.update (φ (x 0)).1 j₀ (y₀ j₀ + r)
      have hsQ : s_pt ∈ Q := by
        intro c
        by_cases hc : c = j₀
        · subst hc; simp [s_pt, abs_of_pos hr]
        · simpa [s_pt, Function.update_of_ne hc] using (φ (x 0)).2 c
      have hsdQ : ⟨s_pt, hsQ⟩ ∈ dQ := ⟨j₀, by simp [s_pt, abs_of_pos hr]⟩
      refine ⟨⟨s_pt, hsQ⟩, hsdQ, fun i c => ?_⟩
      have hci : clamp (x i c) = x i c := hclamp_id _ (hbox i c).1 (hbox i c).2
      have hc0 : clamp (x 0 c) = x 0 c := hclamp_id _ (hbox 0 c).1 (hbox 0 c).2
      by_cases hc : c = j₀
      · subst hc
        simp only [Function.comp_apply, s_pt, Function.update_self, φ, gridPt]
        rw [hci, hpos i]
        have hbj := hgridBary_mem c
        have hdiff_eq : (y₀ c + h * ((K' : ℝ) - gridBary c)) - (y₀ c + r) =
            -h * (1 + gridBary c) := by
          have hr_eq : r = h * (K' + 1 : ℝ) := by dsimp [h]; field_simp
          rw [hr_eq]; ring
        push_cast
        rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hh, abs_of_pos (by linarith)]
        have hlt2 : 1 + gridBary c < 2 := by linarith
        have hε2_le : ε ≤ ε₂ := min_le_right ε₁ ε₂
        nlinarith
      · simp only [Function.comp_apply, s_pt, Function.update_of_ne hc, φ, gridPt, hci, hc0]
        have hsub : (y₀ c + h * ((x i c : ℝ) - gridBary c)) - (y₀ c + h * ((x 0 c : ℝ) - gridBary c)) =
            h * ((x i c - x 0 c : ℤ) : ℝ) := by push_cast; ring
        rw [hsub, abs_mul, abs_of_pos hh]
        have hd1 : |((x i c - x 0 c : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hdiff i 0 c
        have hε2_le : ε ≤ ε₂ := min_le_right ε₁ ε₂
        nlinarith
    · let s_pt : Fin (m + 1) → ℝ := Function.update (φ (x 0)).1 j₀ (y₀ j₀ - r)
      have hsQ : s_pt ∈ Q := by
        intro c
        by_cases hc : c = j₀
        · subst hc; simp [s_pt, abs_of_pos hr]
        · simpa [s_pt, Function.update_of_ne hc] using (φ (x 0)).2 c
      have hsdQ : ⟨s_pt, hsQ⟩ ∈ dQ := ⟨j₀, by simp [s_pt, abs_of_pos hr]⟩
      refine ⟨⟨s_pt, hsQ⟩, hsdQ, fun i c => ?_⟩
      have hci : clamp (x i c) = x i c := hclamp_id _ (hbox i c).1 (hbox i c).2
      have hc0 : clamp (x 0 c) = x 0 c := hclamp_id _ (hbox 0 c).1 (hbox 0 c).2
      by_cases hc : c = j₀
      · subst hc
        simp only [Function.comp_apply, s_pt, Function.update_self, φ, gridPt]
        rw [hci, hneg i]
        have hbj := hgridBary_mem c
        have hdiff_eq : (y₀ c + h * (-(K' : ℝ) - gridBary c)) - (y₀ c - r) =
            h * (1 - gridBary c) := by
          have hr_eq : r = h * (K' + 1 : ℝ) := by dsimp [h]; field_simp
          rw [hr_eq]; ring
        push_cast
        rw [hdiff_eq, abs_mul, abs_of_pos hh, abs_of_pos (by linarith)]
        have hε2_le : ε ≤ ε₂ := min_le_right ε₁ ε₂
        nlinarith
      · simp only [Function.comp_apply, s_pt, Function.update_of_ne hc, φ, gridPt, hci, hc0]
        have hsub : (y₀ c + h * ((x i c : ℝ) - gridBary c)) - (y₀ c + h * ((x 0 c : ℝ) - gridBary c)) =
            h * ((x i c - x 0 c : ℤ) : ℝ) := by push_cast; ring
        rw [hsub, abs_mul, abs_of_pos hh]
        have hd1 : |((x i c - x 0 c : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hdiff i 0 c
        have hε2_le : ε ≤ ε₂ := min_le_right ε₁ ε₂
        nlinarith)
  -- On every simplex (a ∈ Box, π), coboundary g_grid (kuhnVert a π) = spernerCocycle R y₀ (gridPt y₀ h ∘ kuhnVert a π)
  let Box : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Ico (-(K' : ℤ)) (K' : ℤ))
  have hmatch : ∀ a ∈ Box, ∀ π : Equiv.Perm (Fin (m + 1)),
      coboundary g_grid (kuhnVert a π) = spernerCocycle R y₀ (gridPt y₀ h ∘ kuhnVert a π) := by
    intro a ha π
    have hphi : ∀ r : Fin (m + 2), (φ (kuhnVert a π r)).1 = gridPt y₀ h (kuhnVert a π r) := by
      intro r; ext c
      simp only [φ, gridPt]
      have hac := (Fintype.mem_piFinset.mp ha) c
      rw [Finset.mem_Ico] at hac
      have hkv : -(K' : ℤ) ≤ kuhnVert a π r c ∧ kuhnVert a π r c ≤ (K' : ℤ) := by
        simp only [kuhnVert]; split_ifs <;> omega
      rw [hclamp_id _ hkv.1 hkv.2]
    have hcob_eq : coboundary g_grid (kuhnVert a π) = coboundary g (φ ∘ kuhnVert a π) := by
      unfold g_grid; rw [coboundary_pullback]
    rw [hcob_eq]
    have hsp_eq := hQ_van (φ ∘ kuhnVert a π) (by
      intro i j c
      simp only [Function.comp_apply, hphi, gridPt]
      have hsub : (y₀ c + h * ((kuhnVert a π i c : ℝ) - gridBary c)) -
          (y₀ c + h * ((kuhnVert a π j c : ℝ) - gridBary c)) =
          h * ((kuhnVert a π i c - kuhnVert a π j c : ℤ) : ℝ) := by push_cast; ring
      rw [hsub, abs_mul, abs_of_pos hh]
      have hd1 : |kuhnVert a π i c - kuhnVert a π j c| ≤ 1 := by
        simp only [kuhnVert]; rw [abs_le]; split_ifs <;> constructor <;> omega
      have hd1' : |((kuhnVert a π i c - kuhnVert a π j c : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hd1
      have hε1_le : ε ≤ ε₁ := min_le_left ε₁ ε₂
      nlinarith)
    rw [← hsp_eq]
    congr 1; funext r; exact hphi r
  -- Evaluate the sum!
  have hsum_eq : (∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)),
      signR (R := R) π * coboundary g_grid (kuhnVert a π)) = 1 := by
    have h1 : (∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)),
        signR (R := R) π * coboundary g_grid (kuhnVert a π)) =
        ∑ a ∈ Box, ∑ π : Equiv.Perm (Fin (m + 1)),
          signR (R := R) π * (if a = 0 ∧ π = 1 then (1 : R) else 0) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun π _ => ?_
      rw [hmatch a ha π, spernerCocycle_kuhn R hh]
    rw [h1]
    have h0mem : (0 : Fin (m + 1) → ℤ) ∈ Box := by
      rw [Fintype.mem_piFinset]; intro j; simp; omega
    rw [Finset.sum_eq_single (0 : Fin (m + 1) → ℤ)]
    · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
      · simp [signR_one]
      · intro π _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hne
      exact Finset.sum_eq_zero fun π _ => by simp [hne]
    · intro h; exact (h h0mem).elim
  have h01 : (1 : R) = 0 := hsum_eq.symm.trans hstokes
  exact one_ne_zero h01

/-! ## Section 3: Closed Brickwork Cover & Dimension Vanishing -/

/-- General dimension vanishing from a finite closed cover of bounded order:
if a space `Y` admits a finite closed cover `{C i}` of order `≤ d` whose closed stars refine
the vanishing neighborhoods of `δ f` (on `Y`) and `f` (on `B`), then any alternating `(k + 1)`-cocycle
with `d ≤ k + 1` is a relative coboundary on `(Y, B)`. -/
lemma relCoboundary_of_closedCover_order {Y R ι : Type*} [TopologicalSpace Y]
    [CommRing R] [Fintype ι] {k d : ℕ} (hd : d ≤ k + 1)
    {B : Set Y} {f : RawCochain Y R (k + 1)} (hf_alt : IsAlt f)
    (C : ι → Set Y) (hC_closed : ∀ i, IsClosed (C i))
    (hC_cover : ∀ y : Y, ∃ i : ι, y ∈ C i)
    (hC_order : ∀ y : Y, ∃ S : Finset ι, S.card ≤ d ∧ ∀ i, y ∈ C i → i ∈ S)
    (hC_star_Y : ∀ y : Y, ∃ V : Set Y,
      (∀ i, y ∈ C i → C i ⊆ V) ∧
      (∀ x : Fin (k + 3) → Y, (∀ r, x r ∈ V) → coboundary f x = 0))
    (hC_star_B : ∀ y ∈ B, ∃ V : Set Y,
      (∀ i, y ∈ C i → C i ⊆ V) ∧
      (∀ x : Fin (k + 2) → Y, (∀ r, x r ∈ V) → f x = 0)) :
    IsRelCoboundary B f := by
  classical
  -- Choose for each y an index φ y with y ∈ C (φ y), and for each nonempty C i a point p i ∈ C i
  choose φ hφ using hC_cover
  let Ψ : Y → Y := fun y =>
    if h : (C (φ y)).Nonempty then Classical.choose h else y
  have hΨ_mem : ∀ y : Y, Ψ y ∈ C (φ y) := by
    intro y
    have hne : (C (φ y)).Nonempty := ⟨y, hφ y⟩
    simp only [Ψ, dif_pos hne]
    exact Classical.choose_spec hne
  have hΨ_eq : ∀ y₁ y₂ : Y, φ y₁ = φ y₂ → Ψ y₁ = Ψ y₂ := by
    intro y₁ y₂ h
    have h1 : (C (φ y₁)).Nonempty := ⟨y₁, hφ y₁⟩
    have h2 : (C (φ y₂)).Nonempty := ⟨y₂, hφ y₂⟩
    simp only [Ψ, dif_pos h1, dif_pos h2]
    revert h1 h2
    rw [h]
    intros
    rfl
  -- Open neighborhood W y = (⋃_{i : y ∉ C i} C i)ᶜ of y
  let W : Y → Set Y := fun y => (⋃ i ∈ Finset.univ.filter (fun i : ι => y ∉ C i), C i)ᶜ
  have hW_open : ∀ y : Y, IsOpen (W y) := by
    intro y
    exact (isClosed_biUnion_finset fun i _ => hC_closed i).isOpen_compl
  have hW_self : ∀ y : Y, y ∈ W y := by
    intro y hmem
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨i, hni, hi⟩ := hmem
    exact hni hi
  have hW_phi : ∀ y z : Y, z ∈ W y → y ∈ C (φ z) := by
    intro y z hz
    by_contra hny
    apply hz
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨φ z, hny, hφ z⟩
  -- Apply alt_prism_coboundary to Φ = id, Ψ = Ψ
  have hprism : IsRelCoboundary B (fun x => f (Ψ ∘ x) - f (id ∘ x)) := by
    refine alt_prism_coboundary id Ψ hf_alt ?_ ?_
    · intro s
      obtain ⟨V, hV_sub, hV_van⟩ := hC_star_Y s
      refine ⟨W s, hW_open s, hW_self s, fun y hy => hV_van y fun r => ?_⟩
      rcases hy r with ⟨z, hz, hzr⟩ | ⟨z, hz, hzr⟩
      · rw [← hzr]; exact hV_sub (φ z) (hW_phi s z hz) (hφ z)
      · rw [← hzr]; exact hV_sub (φ z) (hW_phi s z hz) (hΨ_mem z)
    · intro s hs
      obtain ⟨V, hV_sub, hV_van⟩ := hC_star_B s hs
      refine ⟨W s, hW_open s, hW_self s, fun y hy => hV_van y fun r => ?_⟩
      rcases hy r with ⟨z, hz, hzr⟩ | ⟨z, hz, hzr⟩
      · rw [← hzr]; exact hV_sub (φ z) (hW_phi s z hz) (hφ z)
      · rw [← hzr]; exact hV_sub (φ z) (hW_phi s z hz) (hΨ_mem z)
  -- Show VanishesNear Set.univ (fun x => f (Ψ ∘ x)) by pigeonhole on S
  have hΨ_van : VanishesNear Set.univ (fun x : Fin (k + 2) → Y => f (Ψ ∘ x)) := by
    intro s _
    refine ⟨W s, hW_open s, hW_self s, fun x hx => ?_⟩
    obtain ⟨S, hS_card, hS_mem⟩ := hC_order s
    have hmap : ∀ r : Fin (k + 2), φ (x r) ∈ S := fun r => hS_mem _ (hW_phi s (x r) (hx r))
    have hnotinj : ¬ Function.Injective (fun r : Fin (k + 2) => (⟨φ (x r), hmap r⟩ : S)) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle
      omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
    have hφ_eq : φ (x r₁) = φ (x r₂) := congrArg Subtype.val heq
    exact hf_alt.2 (Ψ ∘ x) r₁ r₂ hne (hΨ_eq (x r₁) (x r₂) hφ_eq)
  -- Negate the coboundary from hprism and add hΨ_van!
  obtain ⟨g, hg_alt, hg_B, hg_eq⟩ := hprism
  refine ⟨-g, isAlt_neg hg_alt, vanishesNear_neg hg_B, ?_⟩
  have hrew : f - coboundary (-g) = (fun x => f (Ψ ∘ x)) - ((fun x => f (Ψ ∘ x) - f (id ∘ x)) - coboundary g) := by
    ext x
    simp only [Pi.sub_apply, coboundary_neg, Pi.neg_apply, Function.id_comp]
    ring
  rw [hrew]
  exact vanishesNear_sub hΨ_van hg_eq

/-! ### Munkres §50 Closed Brickwork Cover of `ℝ^(m+1)` -/

def brickDelta (m : ℕ) : ℝ := 1 / (2 * (m + 3 : ℝ))

lemma brickDelta_pos (m : ℕ) : 0 < brickDelta m := by
  unfold brickDelta; positivity

lemma brickDelta_mul_bound (m : ℕ) : ((m + 2 : ℕ) : ℝ) * brickDelta m < 1 / 2 := by
  unfold brickDelta
  have hpos : (0 : ℝ) < 2 * (m + 3 : ℝ) := by positivity
  rw [mul_one_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  push_cast; linarith

def brickBox (m : ℕ) (a : Fin (m + 1) → ℤ) (S : Finset (Fin (m + 1))) :
    Set (Fin (m + 1) → ℝ) :=
  {x | ∀ j : Fin (m + 1),
    if j ∈ S then
      |x j - (a j : ℝ)| ≤ ((S.card : ℝ) + 1 / 2) * brickDelta m
    else
      (a j : ℝ) + ((S.card : ℝ) + 1) * brickDelta m ≤ x j ∧
      x j ≤ (a j : ℝ) + 1 - ((S.card : ℝ) + 1) * brickDelta m}

lemma isClosed_brickBox (m : ℕ) (a : Fin (m + 1) → ℤ) (S : Finset (Fin (m + 1))) :
    IsClosed (brickBox m a S) := by
  have heq : brickBox m a S = Set.univ.pi (fun j : Fin (m + 1) =>
      if j ∈ S then
        Set.Icc ((a j : ℝ) - ((S.card : ℝ) + 1 / 2) * brickDelta m)
                ((a j : ℝ) + ((S.card : ℝ) + 1 / 2) * brickDelta m)
      else
        Set.Icc ((a j : ℝ) + ((S.card : ℝ) + 1) * brickDelta m)
                ((a j : ℝ) + 1 - ((S.card : ℝ) + 1) * brickDelta m)) := by
    ext x
    simp only [brickBox, Set.mem_setOf_eq, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    split_ifs
    · simp only [Set.mem_Icc, abs_sub_le_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    · simp only [Set.mem_Icc]
  rw [heq]
  exact isClosed_set_pi fun j _ => by split_ifs <;> exact isClosed_Icc

lemma brickBox_coord_dist {m : ℕ} {a : Fin (m + 1) → ℤ} {S : Finset (Fin (m + 1))}
    {x y : Fin (m + 1) → ℝ} (hx : x ∈ brickBox m a S) (hy : y ∈ brickBox m a S)
    (j : Fin (m + 1)) : |x j - y j| ≤ 1 := by
  have hδ := brickDelta_pos m
  have hcard : (S.card : ℝ) ≤ (m + 1 : ℝ) := by
    have : S.card ≤ m + 1 := by simpa using S.card_le_univ
    exact_mod_cast this
  have hbd := brickDelta_mul_bound m
  have hbd' : ((S.card : ℝ) + 1 / 2) * brickDelta m < 1 / 2 := by
    have : ((S.card : ℝ) + 1 / 2) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : ((S.card : ℝ) + 1 / 2) * brickDelta m ≤ ((m + 2 : ℕ) : ℝ) * brickDelta m :=
      mul_le_mul_of_nonneg_right this hδ.le
    linarith
  have hxj := hx j
  have hyj := hy j
  by_cases hj : j ∈ S
  · rw [if_pos hj] at hxj hyj
    rw [abs_le] at hxj hyj ⊢
    constructor <;> linarith
  · rw [if_neg hj] at hxj hyj
    have hpos1 : (0 : ℝ) ≤ ((S.card : ℝ) + 1) * brickDelta m := by positivity
    rw [abs_le]
    constructor <;> linarith

lemma brickBox_coord_near_a {m : ℕ} {a : Fin (m + 1) → ℤ} {S : Finset (Fin (m + 1))}
    {x : Fin (m + 1) → ℝ} (hx : x ∈ brickBox m a S) (j : Fin (m + 1)) :
    |x j - (a j : ℝ)| ≤ 1 := by
  have hδ := brickDelta_pos m
  have hcard : (S.card : ℝ) ≤ (m + 1 : ℝ) := by
    have : S.card ≤ m + 1 := by simpa using S.card_le_univ
    exact_mod_cast this
  have hbd := brickDelta_mul_bound m
  have hxj := hx j
  by_cases hj : j ∈ S
  · rw [if_pos hj] at hxj
    have h1 : ((S.card : ℝ) + 1 / 2) * brickDelta m ≤ ((m + 2 : ℕ) : ℝ) * brickDelta m := by
      apply mul_le_mul_of_nonneg_right _ hδ.le; push_cast; linarith
    linarith
  · rw [if_neg hj] at hxj
    have hpos1 : (0 : ℝ) ≤ ((S.card : ℝ) + 1) * brickDelta m := by positivity
    rw [abs_le]
    constructor <;> linarith

lemma brickBox_disjoint_same_card {m : ℕ} {a₁ a₂ : Fin (m + 1) → ℤ}
    {S₁ S₂ : Finset (Fin (m + 1))} (hcard : S₁.card = S₂.card)
    {x : Fin (m + 1) → ℝ} (hx₁ : x ∈ brickBox m a₁ S₁) (hx₂ : x ∈ brickBox m a₂ S₂) :
    a₁ = a₂ ∧ S₁ = S₂ := by
  have hδ := brickDelta_pos m
  have hbd := brickDelta_mul_bound m
  have hS1_le : (S₁.card : ℝ) ≤ (m + 1 : ℝ) := by
    have : S₁.card ≤ m + 1 := by simpa using S₁.card_le_univ
    exact_mod_cast this
  have hS : S₁ = S₂ := by
    by_contra hne
    have hsub : ¬ S₁ ⊆ S₂ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    obtain ⟨j, hj1, hj2⟩ := Finset.not_subset.mp hsub
    have h1 := hx₁ j; rw [if_pos hj1] at h1
    have h2 := hx₂ j; rw [if_neg hj2, ← hcard] at h2
    rw [abs_le] at h1
    rcases le_or_gt (a₁ j) (a₂ j) with hle | hlt
    · have hle' : (a₁ j : ℝ) ≤ (a₂ j : ℝ) := by exact_mod_cast hle
      linarith
    · have hge' : (a₂ j : ℝ) + 1 ≤ (a₁ j : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
      linarith
  subst hS
  refine ⟨?_, rfl⟩
  ext j
  have h1 := hx₁ j
  have h2 := hx₂ j
  by_cases hj : j ∈ S₁
  · rw [if_pos hj] at h1 h2
    have hlt_half : ((S₁.card : ℝ) + 1 / 2) * brickDelta m < 1 / 2 := by
      have : ((S₁.card : ℝ) + 1 / 2) * brickDelta m ≤ ((m + 2 : ℕ) : ℝ) * brickDelta m := by
        apply mul_le_mul_of_nonneg_right _ hδ.le; push_cast; linarith
      linarith
    rw [abs_le] at h1 h2
    have hlt1 : (a₁ j : ℝ) < (a₂ j : ℝ) + 1 := by linarith
    have hlt2 : (a₂ j : ℝ) < (a₁ j : ℝ) + 1 := by linarith
    have h1' : a₁ j < a₂ j + 1 := by exact_mod_cast hlt1
    have h2' : a₂ j < a₁ j + 1 := by exact_mod_cast hlt2
    omega
  · rw [if_neg hj] at h1 h2
    have hpos1 : 0 < ((S₁.card : ℝ) + 1) * brickDelta m := by positivity
    have hlt1 : (a₁ j : ℝ) < (a₂ j : ℝ) + 1 := by linarith
    have hlt2 : (a₂ j : ℝ) < (a₁ j : ℝ) + 1 := by linarith
    have h1' : a₁ j < a₂ j + 1 := by exact_mod_cast hlt1
    have h2' : a₂ j < a₁ j + 1 := by exact_mod_cast hlt2
    omega

lemma brickBox_cover (m : ℕ) (x : Fin (m + 1) → ℝ) :
    ∃ (a : Fin (m + 1) → ℤ) (S : Finset (Fin (m + 1))), x ∈ brickBox m a S := by
  classical
  have hδ := brickDelta_pos m
  have hbd := brickDelta_mul_bound m
  let near : ℕ → Finset (Fin (m + 1)) := fun k =>
    Finset.univ.filter (fun j : Fin (m + 1) =>
      |x j - (⌊x j + 1 / 2⌋ : ℝ)| < ((k : ℝ) + 1) * brickDelta m)
  have hex : ∃ k : ℕ, (near k).card ≤ k := by
    refine ⟨m + 1, ?_⟩
    simpa using (near (m + 1)).card_le_univ
  let r := Nat.find hex
  have hr_spec : (near r).card ≤ r := Nat.find_spec hex
  have hr_le : r ≤ m + 1 := Nat.find_min' hex (by simpa using (near (m + 1)).card_le_univ)
  let S := near r
  have hS_card : S.card = r := by
    dsimp only [S]
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · omega
    · have hmin : ¬ (near (r - 1)).card ≤ r - 1 := Nat.find_min hex (by omega)
      have hsub : near (r - 1) ⊆ near r := by
        intro j hj
        simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hlt : ((r - 1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) + 1 := by
          have : (r - 1 : ℕ) ≤ r := Nat.sub_le r 1
          have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
          linarith
        have hmul := mul_le_mul_of_nonneg_right hlt hδ.le
        linarith
      have hcard_le := Finset.card_le_card hsub
      omega
  let a : Fin (m + 1) → ℤ := fun j => if j ∈ S then ⌊x j + 1 / 2⌋ else ⌊x j⌋
  refine ⟨a, S, fun j => ?_⟩
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    simp only [a, if_pos hj, hS_card]
    have hrpos : 0 < r := by
      have : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    have hsub : near (r - 1) ⊆ near r := by
      intro i hi
      simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hlt : ((r - 1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) + 1 := by
        have : (r - 1 : ℕ) ≤ r := Nat.sub_le r 1
        have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      have hmul := mul_le_mul_of_nonneg_right hlt hδ.le
      linarith
    have hmin : ¬ (near (r - 1)).card ≤ r - 1 := Nat.find_min hex (by omega)
    have heq_set : near (r - 1) = S := Finset.eq_of_subset_of_card_le hsub (by rw [hS_card]; omega)
    have hj' : j ∈ near (r - 1) := by rw [heq_set]; exact hj
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
      have : r - 1 + 1 = r := by omega
      exact_mod_cast this
    rw [hcast] at hj'
    linarith
  · rw [if_neg hj]
    simp only [a, if_neg hj, hS_card]
    have hjnot : ((r : ℝ) + 1) * brickDelta m ≤ |x j - (⌊x j + 1 / 2⌋ : ℝ)| := by
      simp only [S, near, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact hj
    have hfl_le : (⌊x j⌋ : ℝ) ≤ x j := Int.floor_le (x j)
    have hfl_lt : x j < (⌊x j⌋ : ℝ) + 1 := Int.lt_floor_add_one (x j)
    have hr_bd : ((r : ℝ) + 1) * brickDelta m < 1 / 2 := by
      have : ((r : ℝ) + 1) ≤ ((m + 2 : ℕ) : ℝ) := by
        have : r + 1 ≤ m + 2 := by omega
        exact_mod_cast this
      have hmul := mul_le_mul_of_nonneg_right this hδ.le
      linarith
    by_cases hhalf : x j - (⌊x j⌋ : ℝ) < 1 / 2
    · have heq_fl : ⌊x j + 1 / 2⌋ = ⌊x j⌋ := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith
      rw [heq_fl, abs_of_nonneg (by linarith)] at hjnot
      constructor <;> linarith
    · have heq_fl : ⌊x j + 1 / 2⌋ = ⌊x j⌋ + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [heq_fl] at hjnot
      push_cast at hjnot
      rw [abs_of_nonpos (by linarith)] at hjnot
      constructor <;> linarith

/-- Scaled finite brickwork cover on any compact subset `K ⊆ ℝ^(m+1)` with diameter `≤ h`
and order `≤ m + 2`. -/
lemma exists_finite_brickCover {m : ℕ} {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K)
    {h : ℝ} (hh : 0 < h) :
    ∃ (N : ℕ) (C : Fin N → Set K),
      (∀ i, IsClosed (C i)) ∧
      (∀ x : K, ∃ i, x ∈ C i) ∧
      (∀ x : K, ∃ S : Finset (Fin N), S.card ≤ m + 2 ∧ ∀ i, x ∈ C i → i ∈ S) ∧
      (∀ i, ∀ x y : K, x ∈ C i → y ∈ C i → dist x y ≤ h) := by
  classical
  -- Compact K is bounded in sup-norm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ K, ∀ j : Fin (m + 1), |x j| ≤ M := by
    have hbdd := hK.isBounded
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (m + 1) → ℝ)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    refine ⟨max R 0, fun x hx j => ?_⟩
    have hdist : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
    have hj : dist (x j) 0 ≤ dist x 0 := dist_le_pi_dist x 0 j
    simp only [Real.dist_eq, sub_zero] at hj
    exact le_trans hj (le_trans hdist (le_max_left R 0))
  obtain ⟨B, hB⟩ := exists_nat_gt (|M| / h + 2)
  let Box : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Icc (-(B : ℤ)) (B : ℤ))
  let AllIdx : Finset ((Fin (m + 1) → ℤ) × Finset (Fin (m + 1))) := Box ×ˢ Finset.univ
  let e : AllIdx ≃ Fin (Fintype.card AllIdx) := Fintype.equivFin AllIdx
  let scaled : AllIdx → Set K := fun idx =>
    {x : K | (h⁻¹ • x.1) ∈ brickBox m idx.1.1 idx.1.2}
  refine ⟨Fintype.card AllIdx, fun i => scaled (e.symm i), ?_, ?_, ?_, ?_⟩
  · intro i
    have hcont : Continuous (fun x : K => h⁻¹ • x.1) :=
      continuous_subtype_val.const_smul h⁻¹
    exact (isClosed_brickBox m _ _).preimage hcont
  · intro x
    obtain ⟨a, S, hx⟩ := brickBox_cover m (h⁻¹ • x.1)
    have ha_mem : a ∈ Box := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hnear := brickBox_coord_near_a hx j
      simp only [Pi.smul_apply, smul_eq_mul] at hnear
      have hxM := hM x.1 x.2 j
      have habs_a : |(a j : ℝ)| < (B : ℝ) := by
        have h1 : |h⁻¹ * x.1 j| ≤ |M| / h := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (le_trans hxM (le_abs_self M)) hh.le
        have h2 : |(a j : ℝ)| ≤ |h⁻¹ * x.1 j| + |h⁻¹ * x.1 j - (a j : ℝ)| := by
          have htri := abs_sub_le (a j : ℝ) (h⁻¹ * x.1 j) 0
          simp only [sub_zero] at htri
          rw [abs_sub_comm (a j : ℝ)] at htri
          linarith
        linarith
      rw [abs_lt] at habs_a
      have h1 : -(B : ℤ) < a j := by exact_mod_cast habs_a.1
      have h2 : a j < (B : ℤ) := by exact_mod_cast habs_a.2
      omega
    refine ⟨e ⟨(a, S), Finset.mem_product.mpr ⟨ha_mem, Finset.mem_univ S⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, scaled, Set.mem_setOf_eq]
    exact hx
  · intro x
    let F := Finset.univ.filter (fun i : Fin (Fintype.card AllIdx) => x ∈ scaled (e.symm i))
    refine ⟨F, ?_, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hinj : Function.Injective (fun i : F => (⟨(e.symm i.1).1.2.card, by
        have := (e.symm i.1).1.2.card_le_univ
        simp only [Fintype.card_fin] at this; omega⟩ : Fin (m + 2))) := by
      intro i₁ i₂ heq
      have hcard : (e.symm i₁.1).1.2.card = (e.symm i₂.1).1.2.card := congrArg Fin.val heq
      have h1 : (h⁻¹ • x.1) ∈ brickBox m (e.symm i₁.1).1.1 (e.symm i₁.1).1.2 :=
        (Finset.mem_filter.mp i₁.2).2
      have h2 : (h⁻¹ • x.1) ∈ brickBox m (e.symm i₂.1).1.1 (e.symm i₂.1).1.2 :=
        (Finset.mem_filter.mp i₂.2).2
      obtain ⟨ha, hS⟩ := brickBox_disjoint_same_card hcard h1 h2
      have hidx : e.symm i₁.1 = e.symm i₂.1 := Subtype.ext (Prod.ext ha hS)
      exact Subtype.ext (e.symm.injective hidx)
    have hle := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_coe, Fintype.card_fin] using hle
  · intro i x y hx hy
    rw [Subtype.dist_eq, dist_pi_le_iff hh.le]
    intro j
    rw [Real.dist_eq]
    have h1 := brickBox_coord_dist hx hy j
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have hfac : h⁻¹ * x.1 j - h⁻¹ * y.1 j = h⁻¹ * (x.1 j - y.1 j) := by ring
    rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh, mul_one] at h1
    exact h1

/-- Dimension vanishing on compact subsets `K ⊆ ℝ^(m+1)`:
for every closed `B ⊆ K` and every `k ≥ m + 1` (so cocycle degree `k + 1 ≥ m + 2`),
every relative cocycle on `(K, B)` is a relative coboundary! -/
theorem dim_vanishing_euclidean {m k : ℕ} (hk : m + 1 ≤ k)
    {R : Type*} [CommRing R]
    {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K)
    {B : Set K} (hB : IsClosed B)
    {f : RawCochain K R (k + 1)} (hf : IsRelCocycle B f) :
    IsRelCoboundary B f := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- Lebesgue number ε₁ for δf on K
  have hleb_K : ∃ ε > (0 : ℝ), ∀ s : K, ∃ V : Set K,
      Metric.ball s ε ⊆ V ∧ (∀ x : Fin (k + 3) → K, (∀ r, x r ∈ V) → coboundary f x = 0) := by
    have hpt : ∀ s : K, ∃ δ > (0 : ℝ), ∃ V : Set K,
        Metric.ball s δ ⊆ V ∧ (∀ x : Fin (k + 3) → K, (∀ r, x r ∈ V) → coboundary f x = 0) := by
      intro s
      obtain ⟨V, hV, hsV, hvan⟩ := hf.2.2 s trivial
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV s hsV
      exact ⟨δ, hδ, V, hball, hvan⟩
    choose δ hδ V hV_sub hV_van using hpt
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
      (fun s : K => Metric.ball s (δ s / 2)) (fun _ => Metric.isOpen_ball)
      (fun s _ => Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (half_pos (hδ s))⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne (fun s => δ s / 2),
        (Finset.lt_inf'_iff hSne).mpr fun s _ => half_pos (hδ s), fun s => ?_⟩
      obtain ⟨s₀, hs₀S, hmem₀⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ s))
      refine ⟨V s₀, fun z hz => hV_sub s₀ ?_, hV_van s₀⟩
      have hle : S.inf' hSne (fun t => δ t / 2) ≤ δ s₀ / 2 := Finset.inf'_le _ hs₀S
      have h1 : dist z s < S.inf' hSne (fun t => δ t / 2) := Metric.mem_ball.mp hz
      have h2 : dist s s₀ < δ s₀ / 2 := Metric.mem_ball.mp hmem₀
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z s s₀])
    · refine ⟨1, zero_lt_one, fun s => ?_⟩
      exfalso; obtain ⟨s₀, hs₀, _⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ s)); exact hSne ⟨s₀, hs₀⟩
  -- Lebesgue number ε₂ for f on B
  have hleb_B : ∃ ε > (0 : ℝ), ∀ s ∈ B, ∃ V : Set K,
      Metric.ball s ε ⊆ V ∧ (∀ x : Fin (k + 2) → K, (∀ r, x r ∈ V) → f x = 0) := by
    have hpt : ∀ s : B, ∃ δ > (0 : ℝ), ∃ V : Set K,
        Metric.ball s.1 δ ⊆ V ∧ (∀ x : Fin (k + 2) → K, (∀ r, x r ∈ V) → f x = 0) := by
      intro s
      obtain ⟨V, hV, hsV, hvan⟩ := hf.2.1 s.1 s.2
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV s.1 hsV
      exact ⟨δ, hδ, V, hball, hvan⟩
    choose δ hδ V hV_sub hV_van using hpt
    obtain ⟨S, hS⟩ := hB.isCompact.elim_finite_subcover
      (fun s : B => Metric.ball s.1 (δ s / 2)) (fun _ => Metric.isOpen_ball)
      (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ ⟨s, hs⟩))⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne (fun s => δ s / 2),
        (Finset.lt_inf'_iff hSne).mpr fun s _ => half_pos (hδ s), fun s hs => ?_⟩
      obtain ⟨s₀, hs₀S, hmem₀⟩ := Set.mem_iUnion₂.mp (hS hs)
      refine ⟨V s₀, fun z hz => hV_sub s₀ ?_, hV_van s₀⟩
      have hle : S.inf' hSne (fun t => δ t / 2) ≤ δ s₀ / 2 := Finset.inf'_le _ hs₀S
      have h1 : dist z s < S.inf' hSne (fun t => δ t / 2) := Metric.mem_ball.mp hz
      have h2 : dist s s₀.1 < δ s₀ / 2 := Metric.mem_ball.mp hmem₀
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z s s₀.1])
    · refine ⟨1, zero_lt_one, fun s hs => ?_⟩
      exfalso; obtain ⟨s₀, hs₀, _⟩ := Set.mem_iUnion₂.mp (hS hs); exact hSne ⟨s₀, hs₀⟩
  obtain ⟨ε₁, hε₁, hK_ball⟩ := hleb_K
  obtain ⟨ε₂, hε₂, hB_ball⟩ := hleb_B
  let h := min ε₁ ε₂ / 2
  have hh : 0 < h := half_pos (lt_min hε₁ hε₂)
  obtain ⟨N, C, hC_closed, hC_cover, hC_order, hC_diam⟩ := exists_finite_brickCover hK hh
  refine relCoboundary_of_closedCover_order (d := m + 2) (by omega) hf.1 C
    hC_closed hC_cover hC_order ?_ ?_
  · intro s
    obtain ⟨V, hV_sub, hV_van⟩ := hK_ball s
    refine ⟨V, fun i hsi z hzi => hV_sub (Metric.mem_ball.mpr ?_), hV_van⟩
    have hd := hC_diam i z s hzi hsi
    have hlt : h < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
    linarith
  · intro s hs
    obtain ⟨V, hV_sub, hV_van⟩ := hB_ball s hs
    refine ⟨V, fun i hsi z hzi => hV_sub (Metric.mem_ball.mpr ?_), hV_van⟩
    have hd := hC_diam i z s hzi hsi
    have hlt : h < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
    linarith

/-! ### Orbit Space `K / G` and Orbit-Space Dimension Vanishing -/

lemma iterate_mod_of_iterate_eq {X : Type*} {p : ℕ} (T : X → X) (hTp : T^[p] = id)
    (k : ℕ) (x : X) : T^[k] x = T^[k % p] x := by
  have hiter : ∀ n : ℕ, ∀ y : X, (T^[p])^[n] y = y := by
    intro n y
    rw [hTp, Function.iterate_id, id_eq]
  have hdiv := Nat.div_add_mod k p
  calc T^[k] x = T^[p * (k / p) + k % p] x := by rw [hdiv]
    _ = T^[p * (k / p)] (T^[k % p] x) := Function.iterate_add_apply T _ _ x
    _ = (T^[p])^[k / p] (T^[k % p] x) := by rw [Function.iterate_mul]
    _ = T^[k % p] x := hiter (k / p) _

/-- Setoid of orbits for a periodic map `T : X → X` with `T^[p] = id` (`p ≥ 1`). -/
def orbitSetoid {X : Type*} {p : ℕ} (hp : 0 < p) (T : X → X) (hTp : T^[p] = id) : Setoid X where
  r x y := ∃ j : Fin p, T^[j.1] x = y
  iseqv :=
    { refl := fun x => ⟨⟨0, hp⟩, rfl⟩
      symm := by
        rintro x y ⟨j, rfl⟩
        refine ⟨⟨(p - j.1) % p, Nat.mod_lt _ hp⟩, ?_⟩
        rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
        have hmod : ((p - j.1) % p + j.1) % p = 0 := by
          have h1 : (p - j.1) % p + j.1 ≡ (p - j.1) + j.1 [MOD p] :=
            Nat.ModEq.add_right j.1 (Nat.mod_modEq _ p)
          rw [Nat.sub_add_cancel (le_of_lt j.2)] at h1
          change ((p - j.1) % p + j.1) % p = p % p at h1
          rw [h1, Nat.mod_self]
        rw [hmod]; rfl
      trans := by
        rintro x y z ⟨j, rfl⟩ ⟨k, rfl⟩
        refine ⟨⟨(k.1 + j.1) % p, Nat.mod_lt _ hp⟩, ?_⟩
        rw [← Function.iterate_add_apply]
        exact (iterate_mod_of_iterate_eq T hTp (k.1 + j.1) x).symm }

def OrbitSpace {X : Type*} {p : ℕ} (hp : 0 < p) (T : X → X) (hTp : T^[p] = id) :=
  Quotient (orbitSetoid hp T hTp)

instance instTopologicalSpaceOrbitSpace {X : Type*} [TopologicalSpace X] {p : ℕ} (hp : 0 < p)
    (T : X → X) (hTp : T^[p] = id) : TopologicalSpace (OrbitSpace hp T hTp) :=
  instTopologicalSpaceQuotient

def orbitProj {X : Type*} {p : ℕ} (hp : 0 < p) (T : X → X) (hTp : T^[p] = id) :
    X → OrbitSpace hp T hTp :=
  Quotient.mk (orbitSetoid hp T hTp)

lemma continuous_orbitProj {X : Type*} [TopologicalSpace X] {p : ℕ} (hp : 0 < p)
    (T : X → X) (hTp : T^[p] = id) : Continuous (orbitProj hp T hTp) :=
  continuous_quot_mk

lemma orbitProj_eq_iff {X : Type*} {p : ℕ} (hp : 0 < p) (T : X → X) (hTp : T^[p] = id)
    (x y : X) : orbitProj hp T hTp x = orbitProj hp T hTp y ↔ ∃ j : Fin p, T^[j.1] x = y :=
  Quotient.eq

lemma orbitProj_iterate {X : Type*} {p : ℕ} (hp : 0 < p) (T : X → X) (hTp : T^[p] = id)
    (k : ℕ) (x : X) : orbitProj hp T hTp (T^[k] x) = orbitProj hp T hTp x := by
  symm
  rw [orbitProj_eq_iff]
  exact ⟨⟨k % p, Nat.mod_lt _ hp⟩, (iterate_mod_of_iterate_eq T hTp k x).symm⟩

lemma orbitProj_preimage_image {X : Type*} {p : ℕ} (hp : 0 < p) (T : X → X) (hTp : T^[p] = id)
    (S : Set X) :
    orbitProj hp T hTp ⁻¹' (orbitProj hp T hTp '' S) = ⋃ j : Fin p, (T^[j.1]) ⁻¹' S := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨y, hyS, hyx⟩
    rw [orbitProj_eq_iff] at hyx
    have hsymm := (orbitSetoid hp T hTp).symm hyx
    obtain ⟨j, hj⟩ := hsymm
    exact ⟨j, by rwa [hj]⟩
  · rintro ⟨j, hj⟩
    exact ⟨T^[j.1] x, hj, orbitProj_iterate hp T hTp j.1 x⟩

lemma isOpenMap_orbitProj {X : Type*} [TopologicalSpace X] {p : ℕ} (hp : 0 < p)
    (T : X ≃ₜ X) (hTp : (T : X → X)^[p] = id) : IsOpenMap (orbitProj hp T hTp) := by
  intro U hU
  change IsOpen (orbitProj hp T hTp ⁻¹' (orbitProj hp T hTp '' U))
  rw [orbitProj_preimage_image]
  exact isOpen_iUnion fun j => hU.preimage (T.continuous.iterate j.1)

lemma isClosedMap_orbitProj {X : Type*} [TopologicalSpace X] {p : ℕ} (hp : 0 < p)
    (T : X ≃ₜ X) (hTp : (T : X → X)^[p] = id) : IsClosedMap (orbitProj hp T hTp) := by
  intro C hC
  rw [← isOpen_compl_iff]
  change IsOpen (orbitProj hp T hTp ⁻¹' (orbitProj hp T hTp '' C)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff, orbitProj_preimage_image]
  exact isClosed_iUnion_of_finite fun j => hC.preimage (T.continuous.iterate j.1)

/-- Dimension vanishing on the orbit space `K / G` for a compact `K ⊆ ℝ^(m+1)` and a period-`p`
homeomorphism `T : K ≃ₜ K`: every relative cocycle of degree `k + 1 ≥ p * (m + 2)` is a coboundary! -/
theorem dim_vanishing_orbit {m p k : ℕ} (hp : 0 < p) (hk : p * (m + 2) ≤ k + 1)
    {R : Type*} [CommRing R]
    {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K)
    (T : K ≃ₜ K) (hTp : (T : K → K)^[p] = id)
    {B : Set K} (hB : IsClosed B)
    {f : RawCochain (OrbitSpace hp T hTp) R (k + 1)}
    (hf : IsRelCocycle (orbitProj hp T hTp '' B) f) :
    IsRelCoboundary (orbitProj hp T hTp '' B) f := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q := orbitProj hp T hTp
  have hq_cont : Continuous q := continuous_orbitProj hp T hTp
  have hq_closed : IsClosedMap q := isClosedMap_orbitProj hp T hTp
  -- Step 1: Uniform mesh h₁ > 0 so that for every x ∈ K, ∃ V_x vanishing for δf with
  -- ∀ y, (∃ j : Fin p, dist y (T^[j] x) < h₁) → q y ∈ V_x
  have hmesh_K : ∃ h₁ > (0 : ℝ), ∀ x : K, ∃ V : Set (OrbitSpace hp T hTp),
      (∀ z : K, (∃ j : Fin p, dist z (T^[j.1] x) < h₁) → q z ∈ V) ∧
      (∀ y : Fin (k + 3) → OrbitSpace hp T hTp, (∀ r, y r ∈ V) → coboundary f y = 0) := by
    have hpt : ∀ x : K, ∃ δ > (0 : ℝ), ∃ V : Set (OrbitSpace hp T hTp),
        (∀ j : Fin p, Metric.ball (T^[j.1] x) δ ⊆ q ⁻¹' V) ∧
        (∀ y : Fin (k + 3) → OrbitSpace hp T hTp, (∀ r, y r ∈ V) → coboundary f y = 0) := by
      intro x
      obtain ⟨V, hV_open, hqxV, hV_van⟩ := hf.2.2 (q x) trivial
      have hpre_open : IsOpen (q ⁻¹' V) := hV_open.preimage hq_cont
      have hforj : ∀ j : Fin p, ∃ δ > (0 : ℝ), Metric.ball (T^[j.1] x) δ ⊆ q ⁻¹' V := by
        intro j
        have hmem : T^[j.1] x ∈ q ⁻¹' V := by
          change orbitProj hp T hTp (T^[j.1] x) ∈ V
          rw [orbitProj_iterate]; exact hqxV
        exact Metric.isOpen_iff.mp hpre_open _ hmem
      choose δj hδj hballj using hforj
      have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne δj, (Finset.lt_inf'_iff hne).mpr fun j _ => hδj j,
        V, fun j z hz => hballj j (Metric.mem_ball.mpr
          (lt_of_lt_of_le (Metric.mem_ball.mp hz) (Finset.inf'_le δj (Finset.mem_univ j)))),
        hV_van⟩
    choose δ hδ V hV_ball hV_van using hpt
    let W : K → Set K := fun x =>
      ⋂ j : Fin p, (T^[j.1]) ⁻¹' Metric.ball (T^[j.1] x) (δ x / 2)
    have hW_open : ∀ x : K, IsOpen (W x) := fun x =>
      isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage (T.continuous.iterate j.1)
    have hW_self : ∀ x : K, x ∈ W x := fun x =>
      Set.mem_iInter.mpr fun j => Metric.mem_ball_self (half_pos (hδ x))
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W hW_open
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hW_self x⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne (fun x => δ x / 2),
        (Finset.lt_inf'_iff hSne).mpr fun x _ => half_pos (hδ x), fun x => ?_⟩
      obtain ⟨x₀, hx₀S, hmem₀⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
      refine ⟨V x₀, fun z ⟨j, hdz⟩ => hV_ball x₀ j ?_, hV_van x₀⟩
      have h1 : dist (T^[j.1] x) (T^[j.1] x₀) < δ x₀ / 2 :=
        Metric.mem_ball.mp (Set.mem_iInter.mp hmem₀ j)
      have hle : S.inf' hSne (fun t => δ t / 2) ≤ δ x₀ / 2 := Finset.inf'_le _ hx₀S
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z (T^[j.1] x) (T^[j.1] x₀)])
    · refine ⟨1, zero_lt_one, fun x => ?_⟩
      exfalso; obtain ⟨x₀, hx₀, _⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x)); exact hSne ⟨x₀, hx₀⟩
  -- Step 2: Uniform mesh h₂ > 0 on B for f
  have hmesh_B : ∃ h₂ > (0 : ℝ), ∀ x ∈ B, ∃ V : Set (OrbitSpace hp T hTp),
      (∀ z : K, (∃ j : Fin p, dist z (T^[j.1] x) < h₂) → q z ∈ V) ∧
      (∀ y : Fin (k + 2) → OrbitSpace hp T hTp, (∀ r, y r ∈ V) → f y = 0) := by
    have hpt : ∀ x : B, ∃ δ > (0 : ℝ), ∃ V : Set (OrbitSpace hp T hTp),
        (∀ j : Fin p, Metric.ball (T^[j.1] x.1) δ ⊆ q ⁻¹' V) ∧
        (∀ y : Fin (k + 2) → OrbitSpace hp T hTp, (∀ r, y r ∈ V) → f y = 0) := by
      intro x
      obtain ⟨V, hV_open, hqxV, hV_van⟩ := hf.2.1 (q x.1) ⟨x.1, x.2, rfl⟩
      have hpre_open : IsOpen (q ⁻¹' V) := hV_open.preimage hq_cont
      have hforj : ∀ j : Fin p, ∃ δ > (0 : ℝ), Metric.ball (T^[j.1] x.1) δ ⊆ q ⁻¹' V := by
        intro j
        have hmem : T^[j.1] x.1 ∈ q ⁻¹' V := by
          change orbitProj hp T hTp (T^[j.1] x.1) ∈ V
          rw [orbitProj_iterate]; exact hqxV
        exact Metric.isOpen_iff.mp hpre_open _ hmem
      choose δj hδj hballj using hforj
      have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne δj, (Finset.lt_inf'_iff hne).mpr fun j _ => hδj j,
        V, fun j z hz => hballj j (Metric.mem_ball.mpr
          (lt_of_lt_of_le (Metric.mem_ball.mp hz) (Finset.inf'_le δj (Finset.mem_univ j)))),
        hV_van⟩
    choose δ hδ V hV_ball hV_van using hpt
    let W : B → Set K := fun x =>
      ⋂ j : Fin p, (T^[j.1]) ⁻¹' Metric.ball (T^[j.1] x.1) (δ x / 2)
    have hW_open : ∀ x : B, IsOpen (W x) := fun x =>
      isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage (T.continuous.iterate j.1)
    have hW_self : ∀ x : B, x.1 ∈ W x := fun x =>
      Set.mem_iInter.mpr fun j => Metric.mem_ball_self (half_pos (hδ x))
    obtain ⟨S, hS⟩ := hB.isCompact.elim_finite_subcover W hW_open
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hW_self ⟨x, hx⟩⟩)
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne (fun x => δ x / 2),
        (Finset.lt_inf'_iff hSne).mpr fun x _ => half_pos (hδ x), fun x hx => ?_⟩
      obtain ⟨x₀, hx₀S, hmem₀⟩ := Set.mem_iUnion₂.mp (hS hx)
      refine ⟨V x₀, fun z ⟨j, hdz⟩ => hV_ball x₀ j ?_, hV_van x₀⟩
      have h1 : dist (T^[j.1] x) (T^[j.1] x₀.1) < δ x₀ / 2 :=
        Metric.mem_ball.mp (Set.mem_iInter.mp hmem₀ j)
      have hle : S.inf' hSne (fun t => δ t / 2) ≤ δ x₀ / 2 := Finset.inf'_le _ hx₀S
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z (T^[j.1] x) (T^[j.1] x₀.1)])
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      exfalso; obtain ⟨x₀, hx₀, _⟩ := Set.mem_iUnion₂.mp (hS hx); exact hSne ⟨x₀, hx₀⟩
  obtain ⟨h₁, hh₁, hK_star⟩ := hmesh_K
  obtain ⟨h₂, hh₂, hB_star⟩ := hmesh_B
  let h := min h₁ h₂ / 2
  have hh : 0 < h := half_pos (lt_min hh₁ hh₂)
  obtain ⟨N, C, hC_closed, hC_cover, hC_order, hC_diam⟩ := exists_finite_brickCover hK hh
  -- Push forward closed cover {C i} to {q '' C i} on OrbitSpace
  refine relCoboundary_of_closedCover_order (d := p * (m + 2)) hk hf.1
    (fun i => q '' C i) (fun i => hq_closed _ (hC_closed i)) ?_ ?_ ?_ ?_
  · intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨i, hi⟩ := hC_cover x
    exact ⟨i, ⟨x, hi, rfl⟩⟩
  · intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    choose Sj hSj_card hSj_mem using fun j : Fin p => hC_order (T^[j.1] x)
    refine ⟨Finset.univ.biUnion Sj, ?_, fun i hi => ?_⟩
    · calc (Finset.univ.biUnion Sj).card
          ≤ ∑ j : Fin p, (Sj j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin p, (m + 2) := Finset.sum_le_sum fun j _ => hSj_card j
        _ = p * (m + 2) := by simp
    · obtain ⟨z, hzC, hqz⟩ := hi
      have hsymm := (orbitSetoid hp T hTp).symm ((orbitProj_eq_iff hp T hTp z x).mp hqz)
      obtain ⟨j, hj⟩ := hsymm
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, hSj_mem j i (by rwa [hj])⟩
  · intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨V, hV_sub, hV_van⟩ := hK_star x
    refine ⟨V, fun i hqi w hw => ?_, hV_van⟩
    obtain ⟨z, hzC, rfl⟩ := hw
    obtain ⟨u, huC, hqu⟩ := hqi
    have hsymm := (orbitSetoid hp T hTp).symm ((orbitProj_eq_iff hp T hTp u x).mp hqu)
    obtain ⟨j, hj⟩ := hsymm
    apply hV_sub z ⟨j, ?_⟩
    rw [hj]
    have hd := hC_diam i z u hzC huC
    have hlt : h < h₁ := lt_of_lt_of_le (half_lt_self (lt_min hh₁ hh₂)) (min_le_left _ _)
    linarith
  · intro y hyB
    obtain ⟨x, hxB, rfl⟩ := hyB
    obtain ⟨V, hV_sub, hV_van⟩ := hB_star x hxB
    refine ⟨V, fun i hqi w hw => ?_, hV_van⟩
    obtain ⟨z, hzC, rfl⟩ := hw
    obtain ⟨u, huC, hqu⟩ := hqi
    have hsymm := (orbitSetoid hp T hTp).symm ((orbitProj_eq_iff hp T hTp u x).mp hqu)
    obtain ⟨j, hj⟩ := hsymm
    apply hV_sub z ⟨j, ?_⟩
    rw [hj]
    have hd := hC_diam i z u hzC huC
    have hlt : h < h₂ := lt_of_lt_of_le (half_lt_self (lt_min hh₁ hh₂)) (min_le_right _ _)
    linarith

/-! ## Section 4: Smith Theory over `ZMod p` -/

section SmithTheory

/-- Pullback of a cochain along `T^[j]`. -/
def pullTk {X R : Type*} {k : ℕ} (T : X → X) (j : ℕ) (f : RawCochain X R k) : RawCochain X R k :=
  fun x => f (T^[j] ∘ x)

/-- Smith difference operator `σ = T^* - 1`. -/
def sigmaOp {X R : Type*} [CommRing R] {k : ℕ} (T : X → X) (f : RawCochain X R k) :
    RawCochain X R k :=
  pullTk T 1 f - f

/-- Smith norm/transfer operator `τ = ∑_{j < p} (T^[j])^*`. -/
def tauOp {X R : Type*} [CommRing R] {k : ℕ} (p : ℕ) (T : X → X) (f : RawCochain X R k) :
    RawCochain X R k :=
  fun x => ∑ j : Fin p, f (T^[j.1] ∘ x)

lemma isAlt_pullTk {X R : Type*} [CommRing R] {k : ℕ} (T : X → X) (j : ℕ)
    {f : RawCochain X R k} (hf : IsAlt f) : IsAlt (pullTk T j f) :=
  isAlt_pullback (T^[j]) hf

lemma isAlt_sigmaOp {X R : Type*} [CommRing R] {k : ℕ} (T : X → X)
    {f : RawCochain X R k} (hf : IsAlt f) : IsAlt (sigmaOp T f) :=
  isAlt_sub (isAlt_pullTk T 1 hf) hf

lemma isAlt_tauOp {X R : Type*} [CommRing R] {k : ℕ} (p : ℕ) (T : X → X)
    {f : RawCochain X R k} (hf : IsAlt f) : IsAlt (tauOp p T f) := by
  constructor
  · intro x σ
    simp only [tauOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp : T^[j.1] ∘ (x ∘ σ) = (T^[j.1] ∘ x) ∘ σ := rfl
    rw [hcomp, hf.1]
  · intro x i₁ i₂ hne hxy
    simp only [tauOp]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact hf.2 (T^[j.1] ∘ x) i₁ i₂ hne (congrArg (T^[j.1]) hxy)

lemma coboundary_pullTk {X R : Type*} [CommRing R] {k : ℕ} (T : X → X) (j : ℕ)
    (f : RawCochain X R k) :
    coboundary (pullTk T j f) = pullTk T j (coboundary f) :=
  coboundary_pullback (T^[j]) f

lemma coboundary_sigmaOp {X R : Type*} [CommRing R] {k : ℕ} (T : X → X)
    (f : RawCochain X R k) :
    coboundary (sigmaOp T f) = sigmaOp T (coboundary f) := by
  unfold sigmaOp
  rw [coboundary_sub, coboundary_pullTk]

lemma coboundary_tauOp {X R : Type*} [CommRing R] {k : ℕ} (p : ℕ) (T : X → X)
    (f : RawCochain X R k) :
    coboundary (tauOp p T f) = tauOp p T (coboundary f) := by
  ext x
  simp only [coboundary, tauOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

lemma sigmaOp_sub {X R : Type*} [CommRing R] {k : ℕ} (T : X → X) (f g : RawCochain X R k) :
    sigmaOp T (f - g) = sigmaOp T f - sigmaOp T g := by
  ext x; simp only [sigmaOp, pullTk, Pi.sub_apply]; ring

lemma sigmaOp_add {X R : Type*} [CommRing R] {k : ℕ} (T : X → X) (f g : RawCochain X R k) :
    sigmaOp T (f + g) = sigmaOp T f + sigmaOp T g := by
  ext x; simp only [sigmaOp, pullTk, Pi.add_apply, Pi.sub_apply]; ring

lemma tauOp_sub {X R : Type*} [CommRing R] {k : ℕ} (p : ℕ) (T : X → X)
    (f g : RawCochain X R k) :
    tauOp p T (f - g) = tauOp p T f - tauOp p T g := by
  ext x; simp only [tauOp, Pi.sub_apply, Finset.sum_sub_distrib]

lemma tauOp_add {X R : Type*} [CommRing R] {k : ℕ} (p : ℕ) (T : X → X)
    (f g : RawCochain X R k) :
    tauOp p T (f + g) = tauOp p T f + tauOp p T g := by
  ext x; simp only [tauOp, Pi.add_apply, Finset.sum_add_distrib]

lemma tauOp_pullT_eq {X R : Type*} [CommRing R] {k p : ℕ} (hp : 0 < p) (T : X → X)
    (hTp : T^[p] = id) (f : RawCochain X R k) :
    pullTk T 1 (tauOp p T f) = tauOp p T f := by
  ext x
  simp only [pullTk, tauOp]
  have hstep : ∀ j : Fin p, T^[j.1] ∘ (T^[1] ∘ x) = T^[(j.1 + 1) % p] ∘ x := by
    intro j; funext r
    simp only [Function.comp_apply, Function.iterate_one]
    rw [← Function.iterate_succ_apply, iterate_mod_of_iterate_eq T hTp]
  simp_rw [hstep]
  let e : Fin p ≃ Fin p :=
    { toFun := fun j => ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩
      invFun := fun j => ⟨(j.1 + p - 1) % p, Nat.mod_lt _ hp⟩
      left_inv := fun j => by
        ext; dsimp
        have h1 : (j.1 + 1) % p + p - 1 ≡ (j.1 + 1) + p - 1 [MOD p] := by
          have := Nat.ModEq.add_right p (Nat.mod_modEq (j.1 + 1) p)
          have hge1 : 1 ≤ (j.1 + 1) % p + p := by omega
          have hge2 : 1 ≤ j.1 + 1 + p := by omega
          change ((j.1 + 1) % p + p - 1) % p = (j.1 + 1 + p - 1) % p
          have ha : (j.1 + 1) % p + p - 1 = (j.1 + 1) % p + (p - 1) := by omega
          have hb : j.1 + 1 + p - 1 = (j.1 + 1) + (p - 1) := by omega
          rw [ha, hb]
          exact Nat.ModEq.add_right (p - 1) (Nat.mod_modEq _ p)
        have h2 : (j.1 + 1 + p - 1) % p = j.1 := by
          have : j.1 + 1 + p - 1 = j.1 + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        change ((j.1 + 1) % p + p - 1) % p = (j.1 + 1 + p - 1) % p at h1
        rw [h1, h2]
      right_inv := fun j => by
        ext; dsimp
        have h1 : (j.1 + p - 1) % p + 1 ≡ (j.1 + p - 1) + 1 [MOD p] :=
          Nat.ModEq.add_right 1 (Nat.mod_modEq _ p)
        have h2 : (j.1 + p - 1 + 1) % p = j.1 := by
          have : j.1 + p - 1 + 1 = j.1 + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        change ((j.1 + p - 1) % p + 1) % p = (j.1 + p - 1 + 1) % p at h1
        rw [h1, h2] }
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

lemma sigmaOp_tauOp {X R : Type*} [CommRing R] {k p : ℕ} (hp : 0 < p) (T : X → X)
    (hTp : T^[p] = id) (f : RawCochain X R k) :
    sigmaOp T (tauOp p T f) = 0 := by
  unfold sigmaOp
  rw [tauOp_pullT_eq hp T hTp f, sub_self]

lemma tauOp_sigmaOp {X R : Type*} [CommRing R] {k p : ℕ} (hp : 0 < p) (T : X → X)
    (hTp : T^[p] = id) (f : RawCochain X R k) :
    tauOp p T (sigmaOp T f) = 0 := by
  have hcomm : tauOp p T (pullTk T 1 f) = pullTk T 1 (tauOp p T f) := by
    ext x
    simp only [tauOp, pullTk]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext r
    simp only [Function.comp_apply, Function.iterate_one]
    rw [← Function.iterate_succ_apply' T j.1 (x r), Function.iterate_succ_apply]
  unfold sigmaOp
  rw [tauOp_sub, hcomm, tauOp_pullT_eq hp T hTp f, sub_self]

lemma vanishesNear_pullTk {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    {T : X → X} (hT : Continuous T) {S : Set X} (hS : ∀ x ∈ S, T x ∈ S) (j : ℕ)
    {f : RawCochain X R k} (hf : VanishesNear S f) :
    VanishesNear S (pullTk T j f) := by
  have hSj : ∀ x ∈ S, T^[j] x ∈ S := by
    induction j with
    | zero => intro x hx; exact hx
    | succ j ih => intro x hx; rw [Function.iterate_succ_apply']; exact hS _ (ih x hx)
  exact vanishesNear_pullback (hT.iterate j) hSj hf

lemma vanishesNear_sigmaOp {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ}
    {T : X → X} (hT : Continuous T) {S : Set X} (hS : ∀ x ∈ S, T x ∈ S)
    {f : RawCochain X R k} (hf : VanishesNear S f) :
    VanishesNear S (sigmaOp T f) :=
  vanishesNear_sub (vanishesNear_pullTk hT hS 1 hf) hf

lemma vanishesNear_tauOp {X R : Type*} [TopologicalSpace X] [CommRing R] {k : ℕ} (p : ℕ)
    {T : X → X} (hT : Continuous T) {S : Set X} (hS : ∀ x ∈ S, T x ∈ S)
    {f : RawCochain X R k} (hf : VanishesNear S f) :
    VanishesNear S (tauOp p T f) := by
  intro s hs
  have hforj : ∀ j : Fin p, ∃ U : Set X, IsOpen U ∧ s ∈ U ∧
      ∀ x : Fin (k + 1) → X, (∀ r, x r ∈ U) → f (T^[j.1] ∘ x) = 0 :=
    fun j => vanishesNear_pullTk hT hS j.1 hf s hs
  choose U hU_open hsU hU_van using hforj
  refine ⟨⋂ j : Fin p, U j, isOpen_iInter_of_finite hU_open,
    Set.mem_iInter.mpr hsU, fun x hx => ?_⟩
  simp only [tauOp]
  refine Finset.sum_eq_zero fun j _ => hU_van j x fun r => Set.mem_iInter.mp (hx r) j

/-- Prime-order distinctness: if `p` is prime, `T^[p] = id`, and `T x ≠ x`, then
`T^[0] x, ..., T^[p-1] x` are pairwise distinct! -/
lemma prime_orbit_injective {X : Type*} {p : ℕ} [Fact p.Prime] {T : X → X}
    (hTp : T^[p] = id) {x : X} (hne : T x ≠ x) :
    Function.Injective (fun j : Fin p => T^[j.1] x) := by
  have hp : p.Prime := Fact.out
  have hlt_absurd : ∀ i j : Fin p, i.1 < j.1 → T^[i.1] x = T^[j.1] x → False := by
    intro i j hlt hij
    let d := j.1 - i.1
    have hd_pos : 0 < d := by omega
    have hd_lt : d < p := by omega
    have hTd : T^[d] x = x := by
      have h1 := congrArg (T^[p - i.1]) hij
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h1
      have ha : p - i.1 + i.1 = p := by omega
      have hb : p - i.1 + j.1 = p + d := by omega
      rw [ha, hb, hTp, id_eq, iterate_mod_of_iterate_eq T hTp,
        Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt] at h1
      exact h1.symm
    have hnotdvd : ¬ (p ∣ d) := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
    have hinj_mod : Function.Injective (fun a : Fin p => (⟨(d * a.1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) := by
      intro a b hab
      have hmod : (d * a.1) % p = (d * b.1) % p := congrArg Fin.val hab
      by_contra hne_ab
      have hlt_ab : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h))
      rcases hlt_ab with h | h
      · have hdvd : p ∣ d * (b.1 - a.1) := by
          have heq : d * b.1 = d * a.1 + d * (b.1 - a.1) := by
            rw [Nat.mul_sub_left_distrib, Nat.add_sub_of_le (Nat.mul_le_mul_left d h.le)]
          have h1 : (d * a.1 + d * (b.1 - a.1)) % p = (d * a.1) % p := by rw [← heq, hmod]
          have h2 : (d * (b.1 - a.1)) % p = 0 := by
            have := Nat.ModEq.add_left_cancel' (d * a.1) (show d * a.1 + d * (b.1 - a.1) ≡ d * a.1 + 0 [MOD p] by
              change (d * a.1 + d * (b.1 - a.1)) % p = (d * a.1 + 0) % p; simpa using h1)
            simpa [Nat.ModEq] using this
          exact Nat.dvd_of_mod_eq_zero h2
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hnotdvd h1
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
      · have hdvd : p ∣ d * (a.1 - b.1) := by
          have heq : d * a.1 = d * b.1 + d * (a.1 - b.1) := by
            rw [Nat.mul_sub_left_distrib, Nat.add_sub_of_le (Nat.mul_le_mul_left d h.le)]
          have h1 : (d * b.1 + d * (a.1 - b.1)) % p = (d * b.1) % p := by rw [← heq, hmod]
          have h2 : (d * (a.1 - b.1)) % p = 0 := by
            have := Nat.ModEq.add_left_cancel' (d * b.1) (show d * b.1 + d * (a.1 - b.1) ≡ d * b.1 + 0 [MOD p] by
              change (d * b.1 + d * (a.1 - b.1)) % p = (d * b.1 + 0) % p; simpa using h1)
            simpa [Nat.ModEq] using this
          exact Nat.dvd_of_mod_eq_zero h2
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hnotdvd h1
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
    have hsurj := Finite.surjective_of_injective hinj_mod
    obtain ⟨a, ha⟩ := hsurj ⟨1, hp.one_lt⟩
    have ha_mul : (d * a.1) % p = 1 := congrArg Fin.val ha
    have hiter_d : ∀ n : ℕ, T^[d * n] x = x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hTd]
    have hT1 : T x = x := by
      calc T x = T^[1] x := rfl
        _ = T^[(d * a.1) % p] x := by rw [ha_mul]
        _ = T^[d * a.1] x := (iterate_mod_of_iterate_eq T hTp (d * a.1) x).symm
        _ = x := hiter_d a.1
    exact hne hT1
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact (hlt_absurd i j hlt hij).elim
  · exact Fin.ext heq
  · exact (hlt_absurd j i hgt hij.symm).elim

/-- Around any non-fixed point `x` in a metric space `K`, there exists `r > 0` such that
the closed balls `T^[j] '' closedBall x r` (`j : Fin p`) are pairwise disjoint! -/
lemma exists_disjoint_closedBall_orbit {K : Type*} [MetricSpace K] {p : ℕ} [Fact p.Prime]
    (T : K ≃ₜ K) (hTp : (T : K → K)^[p] = id) {x : K} (hne : T x ≠ x) :
    ∃ r > (0 : ℝ), ∀ i j : Fin p, i ≠ j →
      Disjoint (T^[i.1] '' Metric.closedBall x r) (T^[j.1] '' Metric.closedBall x r) := by
  have hp : p.Prime := Fact.out
  have hinj := prime_orbit_injective hTp hne
  -- Choose ε > 0 less than half the minimum distance between distinct orbit points
  have hpair : ∀ i j : Fin p, i ≠ j → ∃ ε > (0 : ℝ),
      Disjoint (Metric.closedBall (T^[i.1] x) ε) (Metric.closedBall (T^[j.1] x) ε) := by
    intro i j hij
    have hpos : 0 < dist (T^[i.1] x) (T^[j.1] x) := dist_pos.mpr fun h => hij (hinj h)
    refine ⟨dist (T^[i.1] x) (T^[j.1] x) / 3, by linarith, ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := Metric.mem_closedBall.mp hz1
    have h2 := Metric.mem_closedBall.mp hz2
    have htri := dist_triangle (T^[i.1] x) z (T^[j.1] x)
    rw [dist_comm (T^[i.1] x) z] at htri
    linarith
  have hex_eps : ∃ ε > (0 : ℝ), ∀ i j : Fin p, i ≠ j →
      Disjoint (Metric.closedBall (T^[i.1] x) ε) (Metric.closedBall (T^[j.1] x) ε) := by
    let P := (Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2)
    have hPne : P.Nonempty := by
      refine ⟨(⟨0, hp.pos⟩, ⟨1, hp.one_lt⟩), ?_⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
      norm_num
    let εfun : Fin p × Fin p → ℝ := fun q => dist (T^[q.1.1] x) (T^[q.2.1] x) / 3
    refine ⟨P.inf' hPne εfun, (Finset.lt_inf'_iff hPne).mpr fun q hq => ?_, fun i j hij => ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hpos : 0 < dist (T^[q.1.1] x) (T^[q.2.1] x) := dist_pos.mpr fun h => hq (hinj h)
      dsimp [εfun]; linarith
    · have hmem : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : P.inf' hPne εfun ≤ dist (T^[i.1] x) (T^[j.1] x) / 3 := Finset.inf'_le εfun hmem
      have hpos : 0 < dist (T^[i.1] x) (T^[j.1] x) := dist_pos.mpr fun h => hij (hinj h)
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have h1 := Metric.mem_closedBall.mp hz1
      have h2 := Metric.mem_closedBall.mp hz2
      have htri := dist_triangle (T^[i.1] x) z (T^[j.1] x)
      rw [dist_comm (T^[i.1] x) z] at htri
      linarith
  obtain ⟨ε, hε, hdisj⟩ := hex_eps
  -- By continuity of T^[j] at x, pick r > 0 so T^[j] '' closedBall x r ⊆ closedBall (T^[j] x) ε
  have hcont : ∀ j : Fin p, ∃ r > (0 : ℝ),
      T^[j.1] '' Metric.closedBall x r ⊆ Metric.closedBall (T^[j.1] x) ε := by
    intro j
    have hc := (T.continuous.iterate j.1).continuousAt (x := x)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hmap⟩ := hc ε hε
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Metric.mem_closedBall.mpr (le_of_lt (hmap (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hδ))))
  choose rj hrj hsub using hcont
  have hne_fin : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne_fin rj, (Finset.lt_inf'_iff hne_fin).mpr fun j _ => hrj j,
    fun i j hij => ?_⟩
  have hsub_i : T^[i.1] '' Metric.closedBall x (Finset.univ.inf' hne_fin rj) ⊆
      Metric.closedBall (T^[i.1] x) ε :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (Finset.inf'_le rj (Finset.mem_univ i)))).trans (hsub i)
  have hsub_j : T^[j.1] '' Metric.closedBall x (Finset.univ.inf' hne_fin rj) ⊆
      Metric.closedBall (T^[j.1] x) ε :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (Finset.inf'_le rj (Finset.mem_univ j)))).trans (hsub j)
  exact (hdisj i j hij).mono hsub_i hsub_j

/-- Unordered-set orbit equivalence on `Finset K` (used for canonical alternating orbit reps!). -/
def finsetOrbitSetoid {K : Type*} [DecidableEq K] {p : ℕ} (hp : 0 < p)
    (T : K → K) (hTp : T^[p] = id) : Setoid (Finset K) where
  r S₁ S₂ := ∃ j : Fin p, S₁.image (T^[j.1]) = S₂
  iseqv :=
    { refl := fun S => ⟨⟨0, hp⟩, by simp⟩
      symm := by
        rintro S₁ S₂ ⟨j, rfl⟩
        refine ⟨⟨(p - j.1) % p, Nat.mod_lt _ hp⟩, ?_⟩
        rw [Finset.image_image]
        have hcomp : T^[(p - j.1) % p] ∘ T^[j.1] = id := by
          funext x; simp only [Function.comp_apply, id_eq]
          rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
          have h1 : (p - j.1) % p + j.1 ≡ (p - j.1) + j.1 [MOD p] :=
            Nat.ModEq.add_right j.1 (Nat.mod_modEq _ p)
          rw [Nat.sub_add_cancel (le_of_lt j.2)] at h1
          change ((p - j.1) % p + j.1) % p = p % p at h1
          rw [h1, Nat.mod_self]; rfl
        rw [hcomp, Finset.image_id]
      trans := by
        rintro S₁ S₂ S₃ ⟨j, rfl⟩ ⟨k, rfl⟩
        refine ⟨⟨(k.1 + j.1) % p, Nat.mod_lt _ hp⟩, ?_⟩
        rw [Finset.image_image]
        congr 1; funext x
        simp only [Function.comp_apply]
        rw [← Function.iterate_add_apply]
        exact (iterate_mod_of_iterate_eq T hTp (k.1 + j.1) x).symm }

def FreeFinset {K : Type*} [DecidableEq K] {p : ℕ} (T : K → K) (S : Finset K) : Prop :=
  ∀ j : Fin p, j.1 ≠ 0 → S.image (T^[j.1]) ≠ S

/-- Canonical phase `finsetPhase` of a free finite set `S` relative to its orbit representative:
`S = rep(S).image (T^[phase S])`, permutation-invariant and equivariant under `T`! -/
def finsetPhase {K : Type*} [DecidableEq K] {p : ℕ} (hp : 0 < p)
    (T : K → K) (hTp : T^[p] = id) (S : Finset K) : Fin p := by
  classical
  let q := Quotient.mk (finsetOrbitSetoid hp T hTp) S
  have hex : ∃ j : Fin p, (Quotient.out q).image (T^[j.1]) = S :=
    Quotient.exact (Quotient.out_eq q)
  exact Classical.choose hex

lemma finsetPhase_spec {K : Type*} [DecidableEq K] {p : ℕ} (hp : 0 < p)
    (T : K → K) (hTp : T^[p] = id) (S : Finset K) :
    (Quotient.out (Quotient.mk (finsetOrbitSetoid hp T hTp) S)).image
      (T^[(finsetPhase hp T hTp S).1]) = S :=
  Classical.choose_spec (Quotient.exact (Quotient.out_eq (Quotient.mk (finsetOrbitSetoid hp T hTp) S)))

lemma freeFinset_image {K : Type*} [DecidableEq K] {p : ℕ} (hp : 0 < p)
    {T : K → K} (hTp : T^[p] = id) {S : Finset K} (hfree : FreeFinset (p := p) T S)
    (r : ℕ) : FreeFinset (p := p) T (S.image (T^[r])) := by
  intro j hj heq
  apply hfree j hj
  have hinv := congrArg (fun A : Finset K => A.image (T^[(p - r % p) % p])) heq
  simp only [Finset.image_image] at hinv
  have h1 : T^[(p - r % p) % p] ∘ T^[r] = id := by
    funext x; simp only [Function.comp_apply, id_eq]
    rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
    have hm : (p - r % p) % p + r ≡ (p - r % p) + r % p [MOD p] :=
      Nat.ModEq.add (Nat.mod_modEq _ p) (Nat.mod_modEq r p).symm
    rw [Nat.sub_add_cancel (le_of_lt (Nat.mod_lt r hp))] at hm
    change ((p - r % p) % p + r) % p = p % p at hm
    rw [hm, Nat.mod_self]; rfl
  have h2 : T^[(p - r % p) % p] ∘ (T^[j.1] ∘ T^[r]) = T^[j.1] := by
    funext x; simp only [Function.comp_apply]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      add_right_comm, add_comm ((p - r % p) % p + r), Function.iterate_add_apply]
    have hcomp := congrFun h1 x
    simp only [Function.comp_apply, id_eq] at hcomp
    rw [← Function.iterate_add_apply] at hcomp
    rw [hcomp]
  rw [h2, h1, Finset.image_id] at hinv
  exact hinv

lemma finsetPhase_image {K : Type*} [DecidableEq K] {p : ℕ} (hp : 0 < p)
    {T : K → K} (hTp : T^[p] = id) {S : Finset K} (hfree : FreeFinset (p := p) T S)
    (r : ℕ) :
    finsetPhase hp T hTp (S.image (T^[r])) =
      ⟨((finsetPhase hp T hTp S).1 + r) % p, Nat.mod_lt _ hp⟩ := by
  have hqeq : Quotient.mk (finsetOrbitSetoid hp T hTp) (S.image (T^[r])) =
      Quotient.mk (finsetOrbitSetoid hp T hTp) S := by
    symm; apply Quotient.sound
    refine ⟨⟨r % p, Nat.mod_lt _ hp⟩, ?_⟩
    congr 1; funext x; exact (iterate_mod_of_iterate_eq T hTp r x).symm
  have hspec1 := finsetPhase_spec hp T hTp (S.image (T^[r]))
  rw [hqeq] at hspec1
  have hspec0 := finsetPhase_spec hp T hTp S
  let R₀ := Quotient.out (Quotient.mk (finsetOrbitSetoid hp T hTp) S)
  let a := (finsetPhase hp T hTp (S.image (T^[r]))).1
  let b := ((finsetPhase hp T hTp S).1 + r) % p
  have hspec2 : R₀.image (T^[b]) = S.image (T^[r]) := by
    have : S.image (T^[r]) = (R₀.image (T^[(finsetPhase hp T hTp S).1])).image (T^[r]) := by
      rw [hspec0]
    rw [this, Finset.image_image]
    congr 1; funext x
    simp only [Function.comp_apply]
    rw [← Function.iterate_add_apply, add_comm]
    exact (iterate_mod_of_iterate_eq T hTp _ x).symm
  have heq : R₀.image (T^[a]) = R₀.image (T^[b]) := hspec1.trans hspec2.symm
  -- Apply T^[(p - b) % p] to both sides, then show a = b using FreeFinset R₀!
  have hfree_R0 : FreeFinset (p := p) T R₀ := by
    let jS := finsetPhase hp T hTp S
    have hR0 : R₀ = S.image (T^[(p - jS.1) % p]) := by
      have hspec0' : R₀.image (T^[jS.1]) = S := hspec0
      rw [← hspec0', Finset.image_image]
      have hcomp : T^[(p - jS.1) % p] ∘ T^[jS.1] = id := by
        funext x; simp only [Function.comp_apply, id_eq]
        rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
        have h1 : (p - jS.1) % p + jS.1 ≡ (p - jS.1) + jS.1 [MOD p] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ p)
        rw [Nat.sub_add_cancel (le_of_lt jS.2)] at h1
        change ((p - jS.1) % p + jS.1) % p = p % p at h1
        rw [h1, Nat.mod_self]; rfl
      rw [hcomp, Finset.image_id]
    rw [hR0]
    exact freeFinset_image hp hTp hfree _
  have hinv := congrArg (fun A : Finset K => A.image (T^[(p - b) % p])) heq
  simp only [Finset.image_image] at hinv
  have hR_b : T^[(p - b) % p] ∘ T^[b] = id := by
    funext x; simp only [Function.comp_apply, id_eq]
    rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
    have hblt : b < p := Nat.mod_lt _ hp
    have h1 : (p - b) % p + b ≡ (p - b) + b [MOD p] := Nat.ModEq.add_right b (Nat.mod_modEq _ p)
    rw [Nat.sub_add_cancel (le_of_lt hblt)] at h1
    change ((p - b) % p + b) % p = p % p at h1
    rw [h1, Nat.mod_self]; rfl
  have hR_a : T^[(p - b) % p] ∘ T^[a] = T^[((p - b) % p + a) % p] := by
    funext x; simp only [Function.comp_apply]
    rw [← Function.iterate_add_apply]
    exact iterate_mod_of_iterate_eq T hTp _ x
  rw [hR_b, hR_a, Finset.image_id] at hinv
  have hzero : ((p - b) % p + a) % p = 0 := by
    by_contra hne0
    exact hfree_R0 ⟨((p - b) % p + a) % p, Nat.mod_lt _ hp⟩ hne0 hinv
  have hmod_ab : a ≡ b [MOD p] := by
    have hblt : b < p := Nat.mod_lt _ hp
    have h1 : (p - b) % p + a ≡ 0 [MOD p] := by
      change ((p - b) % p + a) % p = 0 % p; simpa using hzero
    have h2 : b + ((p - b) % p + a) ≡ b + 0 [MOD p] := Nat.ModEq.add_left b h1
    have h3 : b + (p - b) % p + a ≡ b + (p - b) + a [MOD p] :=
      Nat.ModEq.add_right a (Nat.ModEq.add_left b (Nat.mod_modEq _ p))
    rw [add_assoc] at h3
    rw [Nat.add_sub_cancel' (le_of_lt hblt)] at h3
    have h4 : p + a ≡ a [MOD p] := by change (p + a) % p = a % p; rw [Nat.add_mod_left]
    have h5 : a ≡ b [MOD p] := (h4.symm.trans (h3.symm.trans h2)).trans (by simp [Nat.ModEq])
    exact h5
  have halt : a < p := (finsetPhase hp T hTp (S.image (T^[r]))).2
  have hblt : b < p := Nat.mod_lt _ hp
  ext
  change a = b
  change a % p = b % p at hmod_ab
  rwa [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at hmod_ab

/-- Smith Exactness Lemma 1: if `σ f` vanishes near `univ`, then `f = τ h` up to local vanishing! -/
lemma smith_exact_ker_sigma {K : Type*} [MetricSpace K] {p k : ℕ} [Fact p.Prime]
    (T : K ≃ₜ K) (hTp : (T : K → K)^[p] = id)
    {B : Set K} (hB_closed : IsClosed B) (hB_inv : ∀ x ∈ B, T x ∈ B)
    (hF_sub : ∀ x : K, T x = x → x ∈ B)
    {f : RawCochain K (ZMod p) k} (hf_alt : IsAlt f)
    (hf_B : VanishesNear B f) (hf_sig : VanishesNear Set.univ (sigmaOp T f)) :
    ∃ h : RawCochain K (ZMod p) k,
      IsAlt h ∧ VanishesNear B h ∧ VanishesNear Set.univ (tauOp p T h - f) := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  let h : RawCochain K (ZMod p) k := fun x =>
    if FreeFinset (p := p) T (Finset.univ.image x) ∧
       finsetPhase hp0 T hTp (Finset.univ.image x) = ⟨0, hp0⟩ then f x else 0
  refine ⟨h, ?_, ?_, ?_⟩
  · -- IsAlt h
    constructor
    · intro x σ
      have himg : Finset.univ.image (x ∘ σ) = Finset.univ.image x := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, by simpa using hr⟩⟩
      simp only [h, himg]
      split_ifs
      · exact hf_alt.1 x σ
      · simp
    · intro x i j hij hxy
      simp only [h]
      split_ifs
      · exact hf_alt.2 x i j hij hxy
      · rfl
  · -- VanishesNear B h
    intro s hs
    obtain ⟨U, hU_open, hsU, hU_van⟩ := hf_B s hs
    refine ⟨U, hU_open, hsU, fun x hx => ?_⟩
    simp only [h, hU_van x hx, ite_self]
  · -- VanishesNear Set.univ (tauOp p T h - f)
    intro s _
    by_cases hsB : s ∈ B
    · have hB_tau : VanishesNear B (tauOp p T h) := by
        apply vanishesNear_tauOp p T.continuous hB_inv
        intro t ht
        obtain ⟨U, hU_open, htU, hU_van⟩ := hf_B t ht
        exact ⟨U, hU_open, htU, fun x hx => by simp only [h, hU_van x hx, ite_self]⟩
      exact vanishesNear_sub hB_tau hf_B s hsB
    · have hne : T s ≠ s := fun heq => hsB (hF_sub s heq)
      obtain ⟨r, hr, hdisj⟩ := exists_disjoint_closedBall_orbit T hTp hne
      -- Shrink ball so sigmaOp T f vanishes on T^[j] '' W for all j : Fin p
      have hsig_j : ∀ j : Fin p, ∃ U : Set K, IsOpen U ∧ s ∈ U ∧
          ∀ x : Fin (k + 1) → K, (∀ i, x i ∈ U) → sigmaOp T f (T^[j.1] ∘ x) = 0 :=
        fun j => vanishesNear_pullTk (S := Set.univ) T.continuous (fun _ _ => Set.mem_univ _) j.1 hf_sig s trivial
      choose Uj hUj_open hsUj hUj_van using hsig_j
      let W := Metric.ball s r ∩ ⋂ j : Fin p, Uj j
      have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_iInter_of_finite hUj_open)
      have hsW : s ∈ W := ⟨Metric.mem_ball_self hr, Set.mem_iInter.mpr hsUj⟩
      refine ⟨W, hW_open, hsW, fun x hx => ?_⟩
      simp only [Pi.sub_apply, tauOp]
      have hfree : FreeFinset (p := p) T (Finset.univ.image x) := by
        intro j hj heq
        have hx0 : x 0 ∈ Finset.univ.image x := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have hTx0 : T^[j.1] (x 0) ∈ (Finset.univ.image x).image (T^[j.1]) :=
          Finset.mem_image.mpr ⟨x 0, hx0, rfl⟩
        rw [heq] at hTx0
        obtain ⟨r₁, _, hr1⟩ := Finset.mem_image.mp hTx0
        have hdis := hdisj j ⟨0, hp0⟩ (fun h => hj (congrArg Fin.val h))
        refine (Set.disjoint_left.mp hdis) (a := T^[j.1] (x 0)) ?_ ?_
        · exact ⟨x 0, Metric.ball_subset_closedBall (hx 0).1, rfl⟩
        · exact ⟨x r₁, Metric.ball_subset_closedBall (hx r₁).1, by simp [hr1]⟩
      -- Every iterate T^[j] ∘ x gives the same value of f x by sigmaOp T f = 0!
      have hf_iter : ∀ n : ℕ, f (T^[n] ∘ x) = f x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have hmod : T^[n] ∘ x = T^[n % p] ∘ x := by
            funext i; exact iterate_mod_of_iterate_eq T hTp n (x i)
          have hsig0 := hUj_van ⟨n % p, Nat.mod_lt n hp0⟩ x (fun i => Set.mem_iInter.mp (hx i).2 _)
          simp only [sigmaOp, pullTk, Pi.sub_apply] at hsig0
          have hcomp : T^[1] ∘ (T^[n % p] ∘ x) = T^[n + 1] ∘ x := by
            funext i
            simp only [Function.comp_apply, Function.iterate_one]
            rw [← iterate_mod_of_iterate_eq T hTp n (x i)]
            exact (Function.iterate_succ_apply' T n (x i)).symm
          rw [hcomp, ← hmod] at hsig0
          rw [sub_eq_zero.mp hsig0, ih]
      -- In the sum over j : Fin p, ONLY j₀ = (p - phase) % p has phase = 0!
      let ph := (finsetPhase hp0 T hTp (Finset.univ.image x)).1
      let j₀ : Fin p := ⟨(p - ph) % p, Nat.mod_lt _ hp0⟩
      have hterm : ∀ j : Fin p,
          h (T^[j.1] ∘ x) = if j = j₀ then f x else 0 := by
        intro j
        have himg_j : Finset.univ.image (T^[j.1] ∘ x) = (Finset.univ.image x).image (T^[j.1]) := by
          ext z; simp [Function.comp_apply]
        have hfree_j : FreeFinset (p := p) T (Finset.univ.image (T^[j.1] ∘ x)) := by
          rw [himg_j]; exact freeFinset_image hp0 hTp hfree j.1
        have hph_j : finsetPhase hp0 T hTp (Finset.univ.image (T^[j.1] ∘ x)) =
            ⟨(ph + j.1) % p, Nat.mod_lt _ hp0⟩ := by
          rw [himg_j]; exact finsetPhase_image hp0 hTp hfree j.1
        simp only [h, hfree_j, hph_j, true_and, hf_iter j.1]
        by_cases hj : j = j₀
        · rw [if_pos hj, if_pos]
          subst hj
          ext; dsimp [j₀]
          have h1 : ph + (p - ph) % p ≡ ph + (p - ph) [MOD p] :=
            Nat.ModEq.add_left ph (Nat.mod_modEq _ p)
          have hph_lt : ph < p := (finsetPhase hp0 T hTp (Finset.univ.image x)).2
          rw [Nat.add_sub_cancel' (le_of_lt hph_lt)] at h1
          change (ph + (p - ph) % p) % p = p % p at h1
          rw [h1, Nat.mod_self]
        · rw [if_neg hj, if_neg]
          intro h0
          apply hj
          have h0' : (ph + j.1) % p = 0 := congrArg Fin.val h0
          have hph_lt : ph < p := (finsetPhase hp0 T hTp (Finset.univ.image x)).2
          ext; dsimp [j₀]
          by_cases hph0 : ph = 0
          · rw [hph0, zero_add, Nat.mod_eq_of_lt j.2] at h0'
            rw [hph0, Nat.sub_zero, Nat.mod_self, h0']
          · have hlt2p : ph + j.1 < 2 * p := by omega
            have hgep : p ≤ ph + j.1 := by
              by_contra hlt
              rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
            have heq_p : ph + j.1 = p := by
              have : (ph + j.1) % p = ph + j.1 - p := by
                rw [Nat.mod_eq_sub_mod hgep, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp_rw [hterm]
      simp

/-- Smith Exactness Lemma 2: if `τ f` vanishes near `univ`, then `f = σ h` up to local vanishing! -/
lemma smith_exact_ker_tau {K : Type*} [MetricSpace K] {p k : ℕ} [Fact p.Prime]
    (T : K ≃ₜ K) (hTp : (T : K → K)^[p] = id)
    {B : Set K} (hB_closed : IsClosed B) (hB_inv : ∀ x ∈ B, T x ∈ B)
    (hF_sub : ∀ x : K, T x = x → x ∈ B)
    {f : RawCochain K (ZMod p) k} (hf_alt : IsAlt f)
    (hf_B : VanishesNear B f) (hf_tau : VanishesNear Set.univ (tauOp p T f)) :
    ∃ h : RawCochain K (ZMod p) k,
      IsAlt h ∧ VanishesNear B h ∧ VanishesNear Set.univ (sigmaOp T h - f) := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  let h : RawCochain K (ZMod p) k := fun x =>
    if FreeFinset (p := p) T (Finset.univ.image x) then
      let j := (finsetPhase hp0 T hTp (Finset.univ.image x)).1
      ∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x)
    else 0
  refine ⟨h, ?_, ?_, ?_⟩
  · -- IsAlt h
    constructor
    · intro x σ
      have himg : Finset.univ.image (x ∘ σ) = Finset.univ.image x := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, by simpa using hr⟩⟩
      simp only [h, himg]
      split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hcomp : T^[(p - (finsetPhase hp0 T hTp (Finset.univ.image x)).1 + t) % p] ∘ (x ∘ σ) =
            (T^[(p - (finsetPhase hp0 T hTp (Finset.univ.image x)).1 + t) % p] ∘ x) ∘ σ := rfl
        rw [hcomp, hf_alt.1]
      · simp
    · intro x i j hij hxy
      simp only [h]
      split_ifs
      · refine Finset.sum_eq_zero fun t _ => ?_
        exact hf_alt.2 _ i j hij (congrArg (T^[(p - (finsetPhase hp0 T hTp (Finset.univ.image x)).1 + t) % p]) hxy)
      · rfl
  · -- VanishesNear B h
    intro s hs
    have hforj : ∀ r : Fin p, ∃ U : Set K, IsOpen U ∧ s ∈ U ∧
        ∀ x : Fin (k + 1) → K, (∀ i, x i ∈ U) → f (T^[r.1] ∘ x) = 0 :=
      fun r => vanishesNear_pullTk T.continuous hB_inv r.1 hf_B s hs
    choose Ur hUr_open hsUr hUr_van using hforj
    refine ⟨⋂ r : Fin p, Ur r, isOpen_iInter_of_finite hUr_open,
      Set.mem_iInter.mpr hsUr, fun x hx => ?_⟩
    simp only [h]
    split_ifs
    · refine Finset.sum_eq_zero fun t _ => ?_
      exact hUr_van ⟨_, Nat.mod_lt _ hp0⟩ x (fun i => Set.mem_iInter.mp (hx i) _)
    · rfl
  · -- VanishesNear Set.univ (sigmaOp T h - f)
    intro s _
    by_cases hsB : s ∈ B
    · have hB_h : VanishesNear B h := by
        intro t ht
        have hforj : ∀ r : Fin p, ∃ U : Set K, IsOpen U ∧ t ∈ U ∧
            ∀ x : Fin (k + 1) → K, (∀ i, x i ∈ U) → f (T^[r.1] ∘ x) = 0 :=
          fun r => vanishesNear_pullTk T.continuous hB_inv r.1 hf_B t ht
        choose Ur hUr_open htUr hUr_van using hforj
        refine ⟨⋂ r : Fin p, Ur r, isOpen_iInter_of_finite hUr_open,
          Set.mem_iInter.mpr htUr, fun x hx => ?_⟩
        simp only [h]; split_ifs
        · refine Finset.sum_eq_zero fun u _ =>
            hUr_van ⟨_, Nat.mod_lt _ hp0⟩ x (fun i => Set.mem_iInter.mp (hx i) _)
        · rfl
      exact vanishesNear_sub (vanishesNear_sigmaOp T.continuous hB_inv hB_h) hf_B s hsB
    · have hne : T s ≠ s := fun heq => hsB (hF_sub s heq)
      obtain ⟨r, hr, hdisj⟩ := exists_disjoint_closedBall_orbit T hTp hne
      obtain ⟨V, hV_open, hsV, hV_van⟩ := hf_tau s trivial
      let W := Metric.ball s r ∩ V
      refine ⟨W, Metric.isOpen_ball.inter hV_open, ⟨Metric.mem_ball_self hr, hsV⟩, fun x hx => ?_⟩
      simp only [Pi.sub_apply, sigmaOp, pullTk]
      have hfree : FreeFinset (p := p) T (Finset.univ.image x) := by
        intro j hj heq
        have hx0 : x 0 ∈ Finset.univ.image x := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have hTx0 : T^[j.1] (x 0) ∈ (Finset.univ.image x).image (T^[j.1]) :=
          Finset.mem_image.mpr ⟨x 0, hx0, rfl⟩
        rw [heq] at hTx0
        obtain ⟨r₁, _, hr1⟩ := Finset.mem_image.mp hTx0
        have hdis := hdisj j ⟨0, hp0⟩ (fun h => hj (congrArg Fin.val h))
        refine (Set.disjoint_left.mp hdis) (a := T^[j.1] (x 0)) ?_ ?_
        · exact ⟨x 0, Metric.ball_subset_closedBall (hx 0).1, rfl⟩
        · exact ⟨x r₁, Metric.ball_subset_closedBall (hx r₁).1, by simp [hr1]⟩
      have himg1 : Finset.univ.image (T^[1] ∘ x) = (Finset.univ.image x).image (T^[1]) := by
        ext z; simp [Function.comp_apply]
      have hfree1 : FreeFinset (p := p) T (Finset.univ.image (T^[1] ∘ x)) := by
        rw [himg1]; exact freeFinset_image hp0 hTp hfree 1
      have hph1 : finsetPhase hp0 T hTp (Finset.univ.image (T^[1] ∘ x)) =
          ⟨((finsetPhase hp0 T hTp (Finset.univ.image x)).1 + 1) % p, Nat.mod_lt _ hp0⟩ := by
        rw [himg1]; exact finsetPhase_image hp0 hTp hfree 1
      let j := (finsetPhase hp0 T hTp (Finset.univ.image x)).1
      have hj_lt : j < p := (finsetPhase hp0 T hTp (Finset.univ.image x)).2
      simp only [h, if_pos hfree, if_pos hfree1, hph1]
      by_cases hlast : j + 1 < p
      · -- Case j + 1 < p: direct telescoping!
        have hmod_j1 : (j + 1) % p = j + 1 := Nat.mod_eq_of_lt hlast
        change (∑ t ∈ Finset.range ((j + 1) % p),
            f (T^[(p - (j + 1) % p + t) % p] ∘ (T^[1] ∘ x))) -
          (∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x)) - f x = 0
        rw [hmod_j1, Finset.sum_range_succ]
        have hsum_eq :
            (∑ t ∈ Finset.range j, f (T^[(p - (j + 1) + t) % p] ∘ (T^[1] ∘ x))) =
            ∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1; funext i
          simp only [Function.comp_apply, Function.iterate_one]
          rw [← Function.iterate_succ_apply, iterate_mod_of_iterate_eq T hTp]
          have h1 : (p - (j + 1) + t) % p + 1 ≡ (p - (j + 1) + t) + 1 [MOD p] :=
            Nat.ModEq.add_right 1 (Nat.mod_modEq _ p)
          have h2 : p - (j + 1) + t + 1 = p - j + t := by omega
          rw [h2] at h1
          change ((p - (j + 1) + t) % p + 1) % p = (p - j + t) % p at h1
          rw [h1]
        have htop : T^[(p - (j + 1) + j) % p] ∘ (T^[1] ∘ x) = x := by
          funext i
          simp only [Function.comp_apply, Function.iterate_one]
          rw [← Function.iterate_succ_apply, iterate_mod_of_iterate_eq T hTp]
          have h1 : p - (j + 1) + j = p - 1 := by omega
          have h2 : p - 1 < p := by omega
          rw [h1, Nat.mod_eq_of_lt h2, show (p - 1).succ = p by omega, Nat.mod_self]; rfl
        rw [hsum_eq, htop]; ring
      · -- Case j = p - 1: use tauOp p T f x = 0!
        have hj_eq : j = p - 1 := by omega
        have hmod_0 : (j + 1) % p = 0 := by rw [hj_eq, Nat.sub_add_cancel hp0, Nat.mod_self]
        change (∑ t ∈ Finset.range ((j + 1) % p),
            f (T^[(p - (j + 1) % p + t) % p] ∘ (T^[1] ∘ x))) -
          (∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x)) - f x = 0
        rw [hmod_0, Finset.range_zero, Finset.sum_empty, zero_sub]
        have htau0 : ∑ r : Fin p, f (T^[r.1] ∘ x) = 0 := hV_van x (fun i => (hx i).2)
        have hrew : (∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x)) + f x =
            ∑ r : Fin p, f (T^[r.1] ∘ x) := by
          have hps : j + 1 = p := by omega
          have hsum_eq : ∑ i ∈ Finset.range (j + 1), f (T^[i] ∘ x) = ∑ r : Fin p, f (T^[r.1] ∘ x) := by
            rw [hps, ← Fin.sum_univ_eq_sum_range (fun i => f (T^[i] ∘ x)) p]
          rw [← hsum_eq, Finset.sum_range_succ']
          simp only [Function.iterate_zero, Function.id_comp]
          congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hmod_t : (p - j + t) % p = t + 1 := by
            have : p - j + t = t + 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_t]
        calc -(∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x)) - f x
            = -((∑ t ∈ Finset.range j, f (T^[(p - j + t) % p] ∘ x)) + f x) := by ring
          _ = -(∑ r : Fin p, f (T^[r.1] ∘ x)) := by rw [hrew]
          _ = 0 := by rw [htau0, neg_zero]

/-- Smith Exactness Lemma 3 (Quotient Lift): any alternating cochain on `(K, B)` with
`σ f` vanishing near `univ` is locally equal to the pullback of an alternating cochain on
`(OrbitSpace, q '' B)`! -/
lemma smith_quotient_lift {K : Type*} [MetricSpace K] [CompactSpace K] {p k : ℕ} [Fact p.Prime]
    (T : K ≃ₜ K) (hTp : (T : K → K)^[p] = id)
    {B : Set K} (hB_closed : IsClosed B) (hB_inv : ∀ x ∈ B, T x ∈ B)
    (hF_sub : ∀ x : K, T x = x → x ∈ B)
    {f : RawCochain K (ZMod p) k} (hf_alt : IsAlt f)
    (hf_B : VanishesNear B f) (hf_sig : VanishesNear Set.univ (sigmaOp T f)) :
    let hp0 : 0 < p := (Fact.out : p.Prime).pos
    let q := orbitProj hp0 T hTp
    ∃ g : RawCochain (OrbitSpace hp0 T hTp) (ZMod p) k,
      IsAlt g ∧ VanishesNear (q '' B) g ∧
      VanishesNear Set.univ ((fun x => g (q ∘ x)) - f) := by
  classical
  intro hp0 q
  -- Step 1: Cover compact B by finitely many vanishing open sets of f
  have hB_cov : ∀ s : B, ∃ U : Set K, IsOpen U ∧ s.1 ∈ U ∧
      ∀ x : Fin (k + 1) → K, (∀ r, x r ∈ U) → f x = 0 := fun s => hf_B s.1 s.2
  choose UB hUB_open hUB_mem hUB_van using hB_cov
  obtain ⟨SB, hSB⟩ := hB_closed.isCompact.elim_finite_subcover UB hUB_open
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hUB_mem ⟨s, hs⟩⟩)
  let U_B : Set K := ⋃ s ∈ SB, UB s
  have hU_B_open : IsOpen U_B := isOpen_biUnion fun s _ => hUB_open s
  have hB_sub_UB : B ⊆ U_B := hSB
  -- Step 2: Cover compact K \ U_B by finitely many open balls W_i whose closed balls
  -- are disjoint from B and have pairwise disjoint T-translates!
  have hfree_ball : ∀ s ∈ U_Bᶜ, ∃ r > (0 : ℝ),
      Disjoint (Metric.closedBall s r) B ∧
      ∀ i j : Fin p, i ≠ j →
        Disjoint (T^[i.1] '' Metric.closedBall s r) (T^[j.1] '' Metric.closedBall s r) := by
    intro s hs
    have hsB : s ∉ B := fun h => hs (hB_sub_UB h)
    have hne : T s ≠ s := fun heq => hsB (hF_sub s heq)
    obtain ⟨r₁, hr₁, hdisj⟩ := exists_disjoint_closedBall_orbit T hTp hne
    obtain ⟨r₂, hr₂, hballB⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl s hsB
    let r := min r₁ (r₂ / 2)
    have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
    refine ⟨r, hr, ?_, fun i j hij => (hdisj i j hij).mono
      (Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _)))
      (Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _)))⟩
    rw [Set.disjoint_left]
    intro z hz hzB
    exact hballB (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)))) hzB
  have hcomp_compl : IsCompact (U_Bᶜ) := hU_B_open.isClosed_compl.isCompact
  obtain ⟨SW, hSW⟩ := hcomp_compl.elim_finite_subcover
    (fun s : ↥(U_Bᶜ) => Metric.ball s.1 (Classical.choose (hfree_ball s.1 s.2)))
    (fun _ => Metric.isOpen_ball)
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩,
      Metric.mem_ball_self (Classical.choose_spec (hfree_ball s hs)).1⟩)
  let eW : SW ≃ Fin (Fintype.card SW) := Fintype.equivFin SW
  let M := Fintype.card SW
  let ctr : Fin M → K := fun i => (eW.symm i).1.1
  let rad : Fin M → ℝ := fun i => Classical.choose (hfree_ball (eW.symm i).1.1 (eW.symm i).1.2)
  let W : Fin M → Set K := fun i => Metric.ball (ctr i) (rad i)
  let CW : Fin M → Set K := fun i => Metric.closedBall (ctr i) (rad i)
  have hW_open : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
  have hCW_closed : ∀ i, IsClosed (CW i) := fun _ => Metric.isClosed_closedBall
  have hW_sub_CW : ∀ i, W i ⊆ CW i := fun _ => Metric.ball_subset_closedBall
  have hCW_disj_B : ∀ i, Disjoint (CW i) B := fun i =>
    (Classical.choose_spec (hfree_ball (eW.symm i).1.1 (eW.symm i).1.2)).2.1
  have hCW_disj_orb : ∀ i, ∀ a b : Fin p, a ≠ b → Disjoint (T^[a.1] '' CW i) (T^[b.1] '' CW i) :=
    fun i => (Classical.choose_spec (hfree_ball (eW.symm i).1.1 (eW.symm i).1.2)).2.2
  have hW_cover : ∀ s ∉ U_B, ∃ i : Fin M, s ∈ W i := by
    intro s hs
    obtain ⟨u, huSW, hmem⟩ := Set.mem_iUnion₂.mp (hSW hs)
    exact ⟨eW ⟨u, huSW⟩, by simpa [W, ctr, rad] using hmem⟩
  -- Note: on each W i, q is injective!
  have hq_inj_CW : ∀ i, Set.InjOn q (CW i) := by
    intro i x hx y hy hqxy
    obtain ⟨j, hj⟩ := (orbitProj_eq_iff hp0 T hTp x y).mp hqxy
    by_cases hj0 : j.1 = 0
    · rw [hj0] at hj; exact hj
    · exfalso
      have hdis := hCW_disj_orb i j ⟨0, hp0⟩ (fun h => hj0 (congrArg Fin.val h))
      exact (Set.disjoint_left.mp hdis) (a := y) ⟨x, hx, hj⟩ ⟨y, hy, rfl⟩
  -- Define g on OrbitSpace: pick the LEAST i : Fin M such that ∀ r, y r ∈ q '' W i,
  -- uniquely lift y into W i, and apply f!
  let goodSet (y : Fin (k + 1) → OrbitSpace hp0 T hTp) : Finset (Fin M) :=
    Finset.univ.filter (fun i : Fin M => ∀ r : Fin (k + 1), y r ∈ q '' W i)
  let g : RawCochain (OrbitSpace hp0 T hTp) (ZMod p) k := fun y =>
    if h : (goodSet y).Nonempty then
      let i := (goodSet y).min' h
      have hi : ∀ r : Fin (k + 1), y r ∈ q '' W i := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      let lift : Fin (k + 1) → K := fun r => Classical.choose (hi r)
      f lift
    else 0
  -- Helper evaluating g y when i is the least index with ∀ r, y r ∈ q '' W i
  have hg_eval : ∀ (y : Fin (k + 1) → OrbitSpace hp0 T hTp) (i : Fin M)
      (hi : ∀ r, y r ∈ q '' W i) (hmin : ∀ i' : Fin M, (∀ r, y r ∈ q '' W i') → i ≤ i')
      (x : Fin (k + 1) → K) (hxW : ∀ r, x r ∈ CW i) (hqx : q ∘ x = y),
      g y = f x := by
    intro y i hi hmin x hxW hqx
    have hne : (goodSet y).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hmin_eq : (goodSet y).min' hne = i := by
      apply le_antisymm
      · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      · exact hmin _ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    simp only [g, dif_pos hne]
    congr 1; funext r
    have hspec := Classical.choose_spec ((Finset.mem_filter.mp (Finset.min'_mem (goodSet y) hne)).2 r)
    have hmem_CW : Classical.choose ((Finset.mem_filter.mp (Finset.min'_mem (goodSet y) hne)).2 r) ∈ CW i := by
      rw [← hmin_eq]; exact hW_sub_CW _ hspec.1
    exact hq_inj_CW i hmem_CW (hxW r) (hspec.2.trans (congrFun hqx r).symm)
  refine ⟨g, ?_, ?_, ?_⟩
  · -- IsAlt g
    constructor
    · intro y σ
      have hgood_eq : goodSet (y ∘ σ) = goodSet y := by
        ext i; simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun h r => by simpa using h (σ.symm r), fun h r => h (σ r)⟩
      by_cases hne : (goodSet y).Nonempty
      · have hne' : (goodSet (y ∘ σ)).Nonempty := hgood_eq.symm ▸ hne
        let i := (goodSet y).min' hne
        have hi : ∀ r, y r ∈ q '' W i := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmin : ∀ i', (∀ r, y r ∈ q '' W i') → i ≤ i' := fun i' hi' =>
          Finset.min'_le _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
        have hi' := hi
        choose x hxW hqx using hi'
        rw [hg_eval y i hi hmin x (fun r => hW_sub_CW i (hxW r)) (funext hqx)]
        rw [hg_eval (y ∘ σ) i (fun r => hi (σ r))
          (fun i' hi' => hmin i' (fun r => by simpa using hi' (σ.symm r)))
          (x ∘ σ) (fun r => hW_sub_CW i (hxW (σ r))) (by funext r; exact hqx (σ r))]
        exact hf_alt.1 x σ
      · have hne' : ¬ (goodSet (y ∘ σ)).Nonempty := by rwa [hgood_eq]
        simp only [g, dif_neg hne, dif_neg hne', mul_zero]
    · intro y r₁ r₂ hne_r hy
      by_cases hne : (goodSet y).Nonempty
      · let i := (goodSet y).min' hne
        have hi : ∀ r, y r ∈ q '' W i := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmin : ∀ i', (∀ r, y r ∈ q '' W i') → i ≤ i' := fun i' hi' =>
          Finset.min'_le _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
        have hi' := hi
        choose x hxW hqx using hi'
        rw [hg_eval y i hi hmin x (fun r => hW_sub_CW i (hxW r)) (funext hqx)]
        exact hf_alt.2 x r₁ r₂ hne_r (hq_inj_CW i (hW_sub_CW i (hxW r₁)) (hW_sub_CW i (hxW r₂))
          (by rw [hqx r₁, hqx r₂, hy]))
      · simp only [g, dif_neg hne]
  · -- VanishesNear (q '' B) g: outside ⋃ i, q '' CW i, g = 0!
    let OB : Set (OrbitSpace hp0 T hTp) := (⋃ i : Fin M, q '' CW i)ᶜ
    have hOB_open : IsOpen OB :=
      (isClosed_iUnion_of_finite fun i => isClosedMap_orbitProj hp0 T hTp _ (hCW_closed i)).isOpen_compl
    have hB_sub_OB : q '' B ⊆ OB := by
      rintro _ ⟨b, hbB, rfl⟩ hmem
      simp only [Set.mem_iUnion, Set.mem_image] at hmem
      obtain ⟨i, w, hwCW, hqw⟩ := hmem
      obtain ⟨j, hj⟩ := (orbitProj_eq_iff hp0 T hTp b w).mp hqw.symm
      have hB_iter : ∀ n : ℕ, T^[n] b ∈ B := by
        intro n; induction n with
        | zero => exact hbB
        | succ n ih => rw [Function.iterate_succ_apply']; exact hB_inv _ ih
      exact Set.disjoint_left.mp (hCW_disj_B i) hwCW (hj ▸ hB_iter j.1)
    intro y hyB
    refine ⟨OB, hOB_open, hB_sub_OB hyB, fun z hz => ?_⟩
    have hno : ¬ (goodSet z).Nonempty := by
      rintro ⟨i, hi⟩
      have hi' := (Finset.mem_filter.mp hi).2
      apply hz 0
      exact Set.mem_iUnion.mpr ⟨i, Set.image_mono (hW_sub_CW i) (hi' 0)⟩
    simp only [g, dif_neg hno]
  · -- VanishesNear Set.univ ((q^* g) - f)
    intro s _
    -- First get a small open neighborhood Vsig of s on which T^[j]^* (σ f) = 0 for all j : Fin p
    have hsig_j : ∀ j : Fin p, ∃ U : Set K, IsOpen U ∧ s ∈ U ∧
        ∀ x : Fin (k + 1) → K, (∀ r, x r ∈ U) → sigmaOp T f (T^[j.1] ∘ x) = 0 :=
      fun j => vanishesNear_pullTk (S := Set.univ) T.continuous (fun _ _ => Set.mem_univ _) j.1 hf_sig s trivial
    choose Usig hUsig_open hsUsig hUsig_van using hsig_j
    let Vsig := ⋂ j : Fin p, Usig j
    have hVsig_open : IsOpen Vsig := isOpen_iInter_of_finite hUsig_open
    have hsVsig : s ∈ Vsig := Set.mem_iInter.mpr hsUsig
    have hf_iter_Vsig : ∀ x : Fin (k + 1) → K, (∀ r, x r ∈ Vsig) → ∀ n : ℕ, f (T^[n] ∘ x) = f x := by
      intro x hx n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hmod : T^[n] ∘ x = T^[n % p] ∘ x := by
          funext r; exact iterate_mod_of_iterate_eq T hTp n (x r)
        have hsig0 := hUsig_van ⟨n % p, Nat.mod_lt n hp0⟩ x (fun r => Set.mem_iInter.mp (hx r) _)
        simp only [sigmaOp, pullTk, Pi.sub_apply] at hsig0
        have hcomp : T^[1] ∘ (T^[n % p] ∘ x) = T^[n + 1] ∘ x := by
          funext r; simp only [Function.comp_apply, Function.iterate_one]
          rw [← iterate_mod_of_iterate_eq T hTp n (x r)]
          exact (Function.iterate_succ_apply' T n (x r)).symm
        rw [hcomp, ← hmod] at hsig0
        rw [sub_eq_zero.mp hsig0, ih]
    -- Also shrink by avoiding all closed translates T^[j] '' CW i that do not contain s!
    let Vavoid := ⋂ (pij : Fin M × Fin p),
      if s ∈ T^[pij.2.1] '' CW pij.1 then Set.univ else (T^[pij.2.1] '' CW pij.1)ᶜ
    have hVavoid_open : IsOpen Vavoid := by
      refine isOpen_iInter_of_finite fun pij => ?_
      split_ifs
      · exact isOpen_univ
      · have hcl : IsClosed (T^[pij.2.1] '' CW pij.1) := by
          have heq : T^[pij.2.1] '' CW pij.1 = (T^[(p - pij.2.1) % p]) ⁻¹' CW pij.1 := by
            ext z; simp only [Set.mem_image, Set.mem_preimage]
            constructor
            · rintro ⟨w, hw, rfl⟩
              rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
              have h1 : (p - pij.2.1) % p + pij.2.1 ≡ (p - pij.2.1) + pij.2.1 [MOD p] :=
                Nat.ModEq.add_right _ (Nat.mod_modEq _ p)
              rw [Nat.sub_add_cancel (le_of_lt pij.2.2)] at h1
              change ((p - pij.2.1) % p + pij.2.1) % p = p % p at h1
              rw [h1, Nat.mod_self]; exact hw
            · intro hz
              refine ⟨T^[(p - pij.2.1) % p] z, hz, ?_⟩
              rw [← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
              have h1 : pij.2.1 + (p - pij.2.1) % p ≡ pij.2.1 + (p - pij.2.1) [MOD p] :=
                Nat.ModEq.add_left _ (Nat.mod_modEq _ p)
              rw [Nat.add_sub_cancel' (le_of_lt pij.2.2)] at h1
              change (pij.2.1 + (p - pij.2.1) % p) % p = p % p at h1
              rw [h1, Nat.mod_self]; rfl
          rw [heq]
          exact (hCW_closed pij.1).preimage (T.continuous.iterate _)
        exact hcl.isOpen_compl
    have hsVavoid : s ∈ Vavoid := by
      refine Set.mem_iInter.mpr fun pij => ?_
      split_ifs with hs_in
      · trivial
      · exact hs_in
    -- Key property of Vavoid: if x ∈ Vavoid^(k+1) and ∀ r, q (x r) ∈ q '' W i, then ALL x r
    -- lie in the SAME translate T^[j₀] '' CW i, so the lift into CW i is T^[(p - j₀) % p] ∘ x!
    have hlift_uniform : ∀ (x : Fin (k + 1) → K), (∀ r, x r ∈ Vavoid) →
        ∀ (i : Fin M), (∀ r, q (x r) ∈ q '' W i) →
        ∃ j : Fin p, ∀ r, T^[j.1] (x r) ∈ CW i := by
      intro x hx i hqW
      -- From r = 0, q (x 0) ∈ q '' W i, so x 0 ∈ T^[j₀] '' CW i for some j₀ : Fin p
      obtain ⟨w₀, hw₀, hqw₀⟩ := hqW 0
      obtain ⟨j₀, hj₀⟩ := (orbitProj_eq_iff hp0 T hTp w₀ (x 0)).mp hqw₀
      have hx0_in : x 0 ∈ T^[j₀.1] '' CW i := ⟨w₀, hW_sub_CW i hw₀, hj₀⟩
      have hs_in : s ∈ T^[j₀.1] '' CW i := by
        by_contra hs_not
        have hmem := Set.mem_iInter.mp (hx 0) (i, j₀)
        rw [if_neg hs_not] at hmem
        exact hmem hx0_in
      refine ⟨⟨(p - j₀.1) % p, Nat.mod_lt _ hp0⟩, fun r => ?_⟩
      obtain ⟨w, hw, hqw⟩ := hqW r
      obtain ⟨jr, hjr⟩ := (orbitProj_eq_iff hp0 T hTp w (x r)).mp hqw
      have hxr_in : x r ∈ T^[jr.1] '' CW i := ⟨w, hW_sub_CW i hw, hjr⟩
      have hs_in_r : s ∈ T^[jr.1] '' CW i := by
        by_contra hs_not
        have hmem := Set.mem_iInter.mp (hx r) (i, jr)
        rw [if_neg hs_not] at hmem
        exact hmem hxr_in
      have hjeq : jr = j₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (hCW_disj_orb i jr j₀ hne) hs_in_r hs_in
      subst hjeq
      rw [← hjr, ← Function.iterate_add_apply, iterate_mod_of_iterate_eq T hTp]
      have h1 : (p - jr.1) % p + jr.1 ≡ (p - jr.1) + jr.1 [MOD p] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ p)
      rw [Nat.sub_add_cancel (le_of_lt jr.2)] at h1
      change ((p - jr.1) % p + jr.1) % p = p % p at h1
      rw [h1, Nat.mod_self]; exact hW_sub_CW i hw
    by_cases hsUB : s ∈ U_B
    · -- Case 1: s ∈ U_B, so s ∈ UB s₀ where f vanishes!
      obtain ⟨s₀, hs₀, hs_mem⟩ := Set.mem_iUnion₂.mp hsUB
      refine ⟨UB s₀ ∩ Vsig ∩ Vavoid,
        ((hUB_open s₀).inter hVsig_open).inter hVavoid_open,
        ⟨⟨hs_mem, hsVsig⟩, hsVavoid⟩, fun x hx => ?_⟩
      simp only [Pi.sub_apply]
      have hfx0 : f x = 0 := hUB_van s₀ x (fun r => (hx r).1.1)
      by_cases hne : (goodSet (q ∘ x)).Nonempty
      · let i := (goodSet (q ∘ x)).min' hne
        have hi : ∀ r, q (x r) ∈ q '' W i := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmin : ∀ i', (∀ r, q (x r) ∈ q '' W i') → i ≤ i' := fun i' hi' =>
          Finset.min'_le _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
        obtain ⟨j, hjCW⟩ := hlift_uniform x (fun r => (hx r).2) i hi
        have hqeq : q ∘ (T^[j.1] ∘ x) = q ∘ x := by
          funext r; exact orbitProj_iterate hp0 T hTp j.1 (x r)
        rw [hg_eval (q ∘ x) i hi hmin (T^[j.1] ∘ x) hjCW hqeq,
          hf_iter_Vsig x (fun r => (hx r).1.2) j.1, sub_self]
      · simp only [g, dif_neg hne, hfx0, sub_self]
    · -- Case 2: s ∉ U_B, so s ∈ W i₁ for some i₁ : Fin M!
      obtain ⟨i₁, hi₁⟩ := hW_cover s hsUB
      refine ⟨W i₁ ∩ Vsig ∩ Vavoid,
        ((hW_open i₁).inter hVsig_open).inter hVavoid_open,
        ⟨⟨hi₁, hsVsig⟩, hsVavoid⟩, fun x hx => ?_⟩
      simp only [Pi.sub_apply]
      have hne : (goodSet (q ∘ x)).Nonempty :=
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, fun r => ⟨x r, (hx r).1.1, rfl⟩⟩⟩
      let i := (goodSet (q ∘ x)).min' hne
      have hi : ∀ r, q (x r) ∈ q '' W i := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hmin : ∀ i', (∀ r, q (x r) ∈ q '' W i') → i ≤ i' := fun i' hi' =>
        Finset.min'_le _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
      obtain ⟨j, hjCW⟩ := hlift_uniform x (fun r => (hx r).2) i hi
      have hqeq : q ∘ (T^[j.1] ∘ x) = q ∘ x := by
        funext r; exact orbitProj_iterate hp0 T hTp j.1 (x r)
      rw [hg_eval (q ∘ x) i hi hmin (T^[j.1] ∘ x) hjCW hqeq,
        hf_iter_Vsig x (fun r => (hx r).1.2) j.1, sub_self]

/-- **Smith Theory Degree-`(m+1)` Transfer Surjectivity**:
for any compact `K ⊆ ℝ^(m+1)`, prime-order `p` homeomorphism `T : K ≃ₜ K`, closed `T`-invariant
`B ⊆ K` containing `Fix(T)`, and any relative `(m+1)`-cocycle `f₀` on `(K/G, B/G)` over `ZMod p`,
there exists a relative `(m+1)`-cocycle `β` on `(K, B)` such that `q^* f₀ - τ β` vanishes near `univ`! -/
theorem smith_tau_surjective {m p : ℕ} [Fact p.Prime]
    {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K)
    (T : K ≃ₜ K) (hTp : (T : K → K)^[p] = id)
    {B : Set K} (hB_closed : IsClosed B) (hB_inv : ∀ x ∈ B, T x ∈ B)
    (hF_sub : ∀ x : K, T x = x → x ∈ B)
    {f₀ : RawCochain (OrbitSpace (Fact.out : p.Prime).pos T hTp) (ZMod p) (m + 1)}
    (hf₀ : IsRelCocycle (orbitProj (Fact.out : p.Prime).pos T hTp '' B) f₀) :
    ∃ β : RawCochain K (ZMod p) (m + 1),
      IsRelCocycle B β ∧
      VanishesNear Set.univ
        ((fun x => f₀ (orbitProj (Fact.out : p.Prime).pos T hTp ∘ x)) - tauOp p T β) := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q := orbitProj hp0 T hTp
  -- Define P_sigma k (ker σ exactness in degree k + 1) and P_tau k (ker τ exactness in degree k + 1)
  let P_sigma : ℕ → Prop := fun k =>
    ∀ f : RawCochain K (ZMod p) (k + 1),
      IsRelCocycle B f → VanishesNear Set.univ (sigmaOp T f) →
      ∃ g : RawCochain K (ZMod p) k,
        IsAlt g ∧ VanishesNear B g ∧ VanishesNear Set.univ (sigmaOp T g) ∧
        VanishesNear Set.univ (f - coboundary g)
  let P_tau : ℕ → Prop := fun k =>
    ∀ f : RawCochain K (ZMod p) (k + 1),
      IsRelCocycle B f → VanishesNear Set.univ (tauOp p T f) →
      ∃ g : RawCochain K (ZMod p) k,
        IsAlt g ∧ VanishesNear B g ∧ VanishesNear Set.univ (tauOp p T g) ∧
        VanishesNear Set.univ (f - coboundary g)
  -- Base case: P_sigma k holds for all k with p * (m + 2) ≤ k + 1 (from dim_vanishing_orbit!)
  have hP_sigma_base : ∀ k : ℕ, p * (m + 2) ≤ k + 1 → P_sigma k := by
    intro k hk f hf hf_sig
    obtain ⟨g₀, hg₀_alt, hg₀_B, hg₀_eq⟩ :=
      smith_quotient_lift T hTp hB_closed hB_inv hF_sub hf.1 hf.2.1 hf_sig
    -- Show δ g₀ vanishes near univ on OrbitSpace using isOpenMap_orbitProj!
    have hg₀_coc : IsRelCocycle (q '' B) g₀ := by
      refine ⟨hg₀_alt, hg₀_B, fun y _ => ?_⟩
      obtain ⟨s, rfl⟩ := Quotient.exists_rep y
      have hdiff_cob : VanishesNear Set.univ (coboundary (fun x => g₀ (q ∘ x))) := by
        have h1 : coboundary (fun x => g₀ (q ∘ x)) =
            coboundary ((fun x => g₀ (q ∘ x)) - f) + coboundary f := by
          rw [coboundary_sub]; ext x; simp
        rw [h1]
        exact vanishesNear_add (vanishesNear_coboundary hg₀_eq) hf.2.2
      obtain ⟨U, hU_open, hsU, hU_van⟩ := hdiff_cob s trivial
      refine ⟨q '' U, isOpenMap_orbitProj hp0 T hTp U hU_open, ⟨s, hsU, rfl⟩, fun z hz => ?_⟩
      choose u huU hqu using hz
      have hcob_u := hU_van u huU
      rw [coboundary_pullback q g₀] at hcob_u
      dsimp only at hcob_u
      have hcomp : q ∘ u = z := funext hqu
      rwa [hcomp] at hcob_u
    obtain ⟨a₀, ha₀_alt, ha₀_B, ha₀_eq⟩ :=
      dim_vanishing_orbit hp0 hk hK T hTp hB_closed hg₀_coc
    let g : RawCochain K (ZMod p) k := fun x => a₀ (q ∘ x)
    refine ⟨g, isAlt_pullback q ha₀_alt,
      vanishesNear_pullback (S := B) (T := q '' B) (continuous_orbitProj hp0 T hTp)
        (fun x hx => ⟨x, hx, rfl⟩) ha₀_B,
      ?_, ?_⟩
    · have hsig0 : sigmaOp T g = 0 := by
        ext x; simp only [sigmaOp, pullTk, g, Pi.sub_apply, Pi.zero_apply]
        have hcomp : q ∘ (T^[1] ∘ x) = q ∘ x := by
          funext r; exact orbitProj_iterate hp0 T hTp 1 (x r)
        rw [hcomp, sub_self]
      rw [hsig0]; exact vanishesNear_zero Set.univ
    · have hrew : f - coboundary g =
          (fun x => (g₀ - coboundary a₀) (q ∘ x)) - ((fun x => g₀ (q ∘ x)) - f) := by
        ext x
        simp only [Pi.sub_apply, g, coboundary_pullback]
        ring
      rw [hrew]
      exact vanishesNear_sub
        (vanishesNear_pullback (S := Set.univ) (T := Set.univ)
          (continuous_orbitProj hp0 T hTp) (fun _ _ => Set.mem_univ _) ha₀_eq)
        hg₀_eq
  -- Step A: P_sigma (k + 1) → P_tau k for all k ≥ m + 1
  have hStep_tau : ∀ k : ℕ, m + 1 ≤ k → P_sigma (k + 1) → P_tau k := by
    intro k hk hPs f hf hf_tau
    obtain ⟨h, hh_alt, hh_B, hh_sig⟩ :=
      smith_exact_ker_tau T hTp hB_closed hB_inv hF_sub hf.1 hf.2.1 hf_tau
    have hw_coc : IsRelCocycle B (coboundary h) :=
      ⟨isAlt_coboundary hh_alt, vanishesNear_coboundary hh_B,
        by rw [coboundary_coboundary]; exact vanishesNear_zero Set.univ⟩
    have hw_sig : VanishesNear Set.univ (sigmaOp T (coboundary h)) := by
      have hrew : sigmaOp T (coboundary h) = coboundary (sigmaOp T h - f) + coboundary f := by
        rw [coboundary_sub, coboundary_sigmaOp]; ext x; simp
      rw [hrew]
      exact vanishesNear_add (vanishesNear_coboundary hh_sig) hf.2.2
    obtain ⟨g, hg_alt, hg_B, hg_sig, hg_eq⟩ := hPs (coboundary h) hw_coc hw_sig
    have hhg_coc : IsRelCocycle B (h - g) :=
      ⟨isAlt_sub hh_alt hg_alt, vanishesNear_sub hh_B hg_B,
        by rw [coboundary_sub]; exact hg_eq⟩
    obtain ⟨a, ha_alt, ha_B, ha_eq⟩ := dim_vanishing_euclidean hk hK hB_closed hhg_coc
    refine ⟨sigmaOp T a, isAlt_sigmaOp T ha_alt,
      vanishesNear_sigmaOp T.continuous hB_inv ha_B,
      by rw [tauOp_sigmaOp hp0 T hTp]; exact vanishesNear_zero Set.univ, ?_⟩
    have hrew : f - coboundary (sigmaOp T a) =
        sigmaOp T ((h - g) - coboundary a) + sigmaOp T g - (sigmaOp T h - f) := by
      rw [coboundary_sigmaOp, sigmaOp_sub, sigmaOp_sub]
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hrew]
    exact vanishesNear_sub
      (vanishesNear_add (vanishesNear_sigmaOp (S := Set.univ) T.continuous (fun _ _ => Set.mem_univ _) ha_eq) hg_sig)
      hh_sig
  -- Step B: P_tau (k + 1) → P_sigma k for all k ≥ m + 1
  have hStep_sigma : ∀ k : ℕ, m + 1 ≤ k → P_tau (k + 1) → P_sigma k := by
    intro k hk hPt f hf hf_sig
    obtain ⟨h, hh_alt, hh_B, hh_tau⟩ :=
      smith_exact_ker_sigma T hTp hB_closed hB_inv hF_sub hf.1 hf.2.1 hf_sig
    have hw_coc : IsRelCocycle B (coboundary h) :=
      ⟨isAlt_coboundary hh_alt, vanishesNear_coboundary hh_B,
        by rw [coboundary_coboundary]; exact vanishesNear_zero Set.univ⟩
    have hw_tau : VanishesNear Set.univ (tauOp p T (coboundary h)) := by
      have hrew : tauOp p T (coboundary h) = coboundary (tauOp p T h - f) + coboundary f := by
        rw [coboundary_sub, coboundary_tauOp]; ext x; simp
      rw [hrew]
      exact vanishesNear_add (vanishesNear_coboundary hh_tau) hf.2.2
    obtain ⟨g, hg_alt, hg_B, hg_tau, hg_eq⟩ := hPt (coboundary h) hw_coc hw_tau
    have hhg_coc : IsRelCocycle B (h - g) :=
      ⟨isAlt_sub hh_alt hg_alt, vanishesNear_sub hh_B hg_B,
        by rw [coboundary_sub]; exact hg_eq⟩
    obtain ⟨a, ha_alt, ha_B, ha_eq⟩ := dim_vanishing_euclidean hk hK hB_closed hhg_coc
    refine ⟨tauOp p T a, isAlt_tauOp p T ha_alt,
      vanishesNear_tauOp p T.continuous hB_inv ha_B,
      by rw [sigmaOp_tauOp hp0 T hTp]; exact vanishesNear_zero Set.univ, ?_⟩
    have hrew : f - coboundary (tauOp p T a) =
        tauOp p T ((h - g) - coboundary a) + tauOp p T g - (tauOp p T h - f) := by
      rw [coboundary_tauOp, tauOp_sub, tauOp_sub]
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hrew]
    exact vanishesNear_sub
      (vanishesNear_add (vanishesNear_tauOp (S := Set.univ) p T.continuous (fun _ _ => Set.mem_univ _) ha_eq) hg_tau)
      hh_tau
  -- Downward induction from N = p * (m + 2) down to m + 1
  let N := p * (m + 2)
  have hN_ge : m + 1 ≤ N := by
    have hp2 : 2 ≤ p := hp.two_le
    dsimp only [N]
    nlinarith
  have hboth_N : P_sigma N ∧ P_tau N := by
    refine ⟨hP_sigma_base N (by omega), hStep_tau N hN_ge (hP_sigma_base (N + 1) (by omega))⟩
  have hdown : ∀ d : ℕ, d ≤ N - (m + 1) → P_sigma (N - d) ∧ P_tau (N - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hboth_N
    | succ d ih =>
      intro hd
      obtain ⟨hPs, hPt⟩ := ih (by omega)
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      rw [← hsucc] at hPs hPt
      exact ⟨hStep_sigma (N - (d + 1)) (by omega) hPt, hStep_tau (N - (d + 1)) (by omega) hPs⟩
  have hPt_m1 : P_tau (m + 1) := by
    have h := (hdown (N - (m + 1)) le_rfl).2
    rwa [Nat.sub_sub_self hN_ge] at h
  -- Final 5-line deduction: pull back f₀ to K, lift through τ, adjust by P_tau (m + 1)!
  let f : RawCochain K (ZMod p) (m + 1) := fun x => f₀ (q ∘ x)
  have hf_coc : IsRelCocycle B f :=
    ⟨isAlt_pullback q hf₀.1,
      vanishesNear_pullback (S := B) (T := q '' B) (continuous_orbitProj hp0 T hTp)
        (fun x hx => ⟨x, hx, rfl⟩) hf₀.2.1,
      by rw [coboundary_pullback]
         exact vanishesNear_pullback (S := Set.univ) (T := Set.univ)
           (continuous_orbitProj hp0 T hTp) (fun _ _ => Set.mem_univ _) hf₀.2.2⟩
  have hf_sig : VanishesNear Set.univ (sigmaOp T f) := by
    have h0 : sigmaOp T f = 0 := by
      ext x; simp only [sigmaOp, pullTk, f, Pi.sub_apply, Pi.zero_apply]
      have hcomp : q ∘ (T^[1] ∘ x) = q ∘ x := by
        funext r; exact orbitProj_iterate hp0 T hTp 1 (x r)
      rw [hcomp, sub_self]
    rw [h0]; exact vanishesNear_zero Set.univ
  obtain ⟨h, hh_alt, hh_B, hh_tau⟩ :=
    smith_exact_ker_sigma T hTp hB_closed hB_inv hF_sub hf_coc.1 hf_coc.2.1 hf_sig
  have hw_coc : IsRelCocycle B (coboundary h) :=
    ⟨isAlt_coboundary hh_alt, vanishesNear_coboundary hh_B,
      by rw [coboundary_coboundary]; exact vanishesNear_zero Set.univ⟩
  have hw_tau : VanishesNear Set.univ (tauOp p T (coboundary h)) := by
    have hrew : tauOp p T (coboundary h) = coboundary (tauOp p T h - f) + coboundary f := by
      rw [coboundary_sub, coboundary_tauOp]; ext x; simp
    rw [hrew]
    exact vanishesNear_add (vanishesNear_coboundary hh_tau) hf_coc.2.2
  obtain ⟨g, hg_alt, hg_B, hg_tau, hg_eq⟩ := hPt_m1 (coboundary h) hw_coc hw_tau
  refine ⟨h - g, ⟨isAlt_sub hh_alt hg_alt, vanishesNear_sub hh_B hg_B,
    by rw [coboundary_sub]; exact hg_eq⟩, ?_⟩
  have hrew : f - tauOp p T (h - g) = tauOp p T g - (tauOp p T h - f) := by
    rw [tauOp_sub]; ext x; simp only [Pi.sub_apply]; ring
  exact hrew ▸ vanishesNear_sub hg_tau hh_tau

end SmithTheory

/-! ## Section 5: Local Newman, Global Newman, and Main Theorem `H2` -/

/-- Helper: sum of relative coboundaries over a `Finset` is a relative coboundary. -/
lemma isRelCoboundary_finset_sum {X R ι : Type*} [TopologicalSpace X] [CommRing R] {m : ℕ}
    {A : Set X} (s : Finset ι) (f : ι → RawCochain X R (m + 1))
    (hf : ∀ i ∈ s, IsRelCoboundary A (f i)) :
    IsRelCoboundary A (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨(0 : RawCochain X R m), isAlt_zero, vanishesNear_zero A,
      by rw [coboundary_zero]; convert vanishesNear_zero (X := X) (R := R) Set.univ; ext x; simp⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := isRelCoboundary_add h1 h2
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rwa [heq]

/-- **Local Newman's Theorem**: if a prime-order `p` homeomorphism `T : X ≃ₜ X` moves every point
in the coordinate ball `closedBall 0 3` (under a chart `ψ` covering `closedBall 0 4`) by `< 1/10`
for all powers `T^[k]` (`k < p`), then `T` fixes the entire unit ball `ball 0 1`! -/
theorem local_newman {m p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ X) (hTp : (T : X → X)^[p] = id)
    (ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ))
    (htarg : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target)
    (hsmall : ∀ (k : Fin p) (y : Fin (m + 1) → ℝ), y ∈ Metric.closedBall 0 3 →
      T^[k.1] (ψ.symm y) ∈ ψ.source ∧ dist (ψ (T^[k.1] (ψ.symm y))) y < 1 / 10) :
    ∀ y ∈ Metric.ball (0 : Fin (m + 1) → ℝ) 1, T (ψ.symm y) = ψ.symm y := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  intro y₀ hy₀
  by_contra hne_y0
  have hy0_norm : dist y₀ 0 < 1 := Metric.mem_ball.mp hy₀
  have hcb2_sub_cb3 : Metric.closedBall y₀ 2 ⊆ Metric.closedBall (0 : Fin (m + 1) → ℝ) 3 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    linarith [dist_triangle z y₀ 0]
  have hcb3_sub_targ : Metric.closedBall (0 : Fin (m + 1) → ℝ) 3 ⊆ ψ.target :=
    (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4)).trans htarg
  -- Local chart map S z = ψ (T (ψ.symm z))
  let S : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun z => ψ (T (ψ.symm z))
  have hS_iter : ∀ z ∈ Metric.closedBall y₀ 2, ∀ j : ℕ,
      S^[j] z = ψ (T^[j] (ψ.symm z)) ∧ ψ.symm (S^[j] z) = T^[j] (ψ.symm z) := by
    intro z hz j
    have hz3 : z ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) 3 := hcb2_sub_cb3 hz
    induction j with
    | zero =>
      exact ⟨(ψ.right_inv (hcb3_sub_targ hz3)).symm, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply' S j z, Function.iterate_succ_apply' T j (ψ.symm z)]
      have h1 : S (S^[j] z) = ψ (T (T^[j] (ψ.symm z))) := by
        simp only [S, ih.2]
      refine ⟨h1, ?_⟩
      rw [h1]
      have hsrc : T (T^[j] (ψ.symm z)) ∈ ψ.source := by
        rw [← Function.iterate_succ_apply' T j (ψ.symm z), iterate_mod_of_iterate_eq T hTp]
        exact (hsmall ⟨(j + 1) % p, Nat.mod_lt _ hp0⟩ z hz3).1
      exact ψ.left_inv hsrc
  have hS_p : ∀ z ∈ Metric.closedBall y₀ 2, S^[p] z = z := by
    intro z hz
    rw [(hS_iter z hz p).1, hTp, id_eq]
    exact ψ.right_inv (hcb3_sub_targ (hcb2_sub_cb3 hz))
  have hS_dist : ∀ z ∈ Metric.closedBall y₀ 2, ∀ k : Fin p, dist (S^[k.1] z) z < 1 / 10 := by
    intro z hz k
    rw [(hS_iter z hz k.1).1]
    exact (hsmall k z (hcb2_sub_cb3 hz)).2
  have hS_cont_on : ∀ j : ℕ, ContinuousOn (S^[j]) (Metric.closedBall y₀ 2) := by
    intro j
    have heq : Set.EqOn (S^[j]) (fun z => ψ (T^[j] (ψ.symm z))) (Metric.closedBall y₀ 2) :=
      fun z hz => (hS_iter z hz j).1
    refine ContinuousOn.congr ?_ heq
    refine ψ.continuousOn.comp ((T.continuous.iterate j).continuousOn.comp
      (ψ.continuousOn_symm.mono (hcb2_sub_cb3.trans hcb3_sub_targ)) (Set.mapsTo_univ _ _)) ?_
    intro z hz
    dsimp only
    rw [iterate_mod_of_iterate_eq T hTp]
    exact (hsmall ⟨j % p, Nat.mod_lt _ hp0⟩ z (hcb2_sub_cb3 hz)).1
  -- Define compact S-invariant set K = ⋃ k : Fin p, S^[k] '' closedBall y₀ 1.8
  let K₀ : Set (Fin (m + 1) → ℝ) := Metric.closedBall y₀ (9 / 5)
  have hK0_sub_cb2 : K₀ ⊆ Metric.closedBall y₀ 2 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hK0_comp : IsCompact K₀ := isCompact_closedBall y₀ (9 / 5)
  let K : Set (Fin (m + 1) → ℝ) := ⋃ k : Fin p, S^[k.1] '' K₀
  have hK_comp : IsCompact K := isCompact_iUnion fun k =>
    hK0_comp.image_of_continuousOn ((hS_cont_on k.1).mono hK0_sub_cb2)
  have hK0_sub_K : K₀ ⊆ K := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨0, hp0⟩, z, hz, rfl⟩
  have hK_sub_cb2 : K ⊆ Metric.closedBall y₀ 2 := by
    intro w hw
    obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.mp hw
    have hd1 : dist (S^[k.1] z) z < 1 / 10 := hS_dist z (hK0_sub_cb2 hz) k
    have hd2 : dist z y₀ ≤ 9 / 5 := Metric.mem_closedBall.mp hz
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle (S^[k.1] z) z y₀])
  have hK_inv : ∀ w ∈ K, S w ∈ K := by
    intro w hw
    obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.mp hw
    refine Set.mem_iUnion.mpr ⟨⟨(k.1 + 1) % p, Nat.mod_lt _ hp0⟩, z, hz, ?_⟩
    dsimp only
    rw [← Function.iterate_succ_apply' S k.1 z]
    have h1 := (hS_iter z (hK0_sub_cb2 hz) (k.1 + 1)).1
    have h2 := (hS_iter z (hK0_sub_cb2 hz) ((k.1 + 1) % p)).1
    rw [h1, h2, iterate_mod_of_iterate_eq T hTp (k.1 + 1)]
  have hK_inv_iter : ∀ n : ℕ, ∀ w ∈ K, S^[n] w ∈ K := by
    intro n; induction n with
    | zero => intro w hw; exact hw
    | succ n ih => intro w hw; rw [Function.iterate_succ_apply']; exact hK_inv _ (ih w hw)
  -- Homeomorphism T_K : K ≃ₜ K of order p
  let T_K : K ≃ₜ K :=
    { toFun := fun w => ⟨S w.1, hK_inv w.1 w.2⟩
      invFun := fun w => ⟨S^[p - 1] w.1, hK_inv_iter (p - 1) w.1 w.2⟩
      left_inv := fun w => by
        apply Subtype.ext; dsimp
        rw [← Function.iterate_succ_apply S (p - 1) w.1, show (p - 1).succ = p by omega]
        exact hS_p w.1 (hK_sub_cb2 w.2)
      right_inv := fun w => by
        apply Subtype.ext; dsimp
        rw [← Function.iterate_succ_apply' S (p - 1) w.1, show (p - 1).succ = p by omega]
        exact hS_p w.1 (hK_sub_cb2 w.2)
      continuous_toFun := ((hS_cont_on 1).mono hK_sub_cb2).comp_continuous continuous_subtype_val (fun w => w.2)
        |> Continuous.subtype_mk <| _
      continuous_invFun := ((hS_cont_on (p - 1)).mono hK_sub_cb2).comp_continuous continuous_subtype_val (fun w => w.2)
        |> Continuous.subtype_mk <| _ }
  have hTK_val : ∀ (n : ℕ) (w : K), (T_K^[n] w).1 = S^[n] w.1 := by
    intro n; induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg S (ih w)
  have hTp_K : (T_K : K → K)^[p] = id := by
    funext w; apply Subtype.ext; rw [hTK_val, id_eq]; exact hS_p w.1 (hK_sub_cb2 w.2)
  -- Closed T_K-invariant sets F, L, B = F ∪ L
  let F : Set K := {x : K | T_K x = x}
  let L : Set K := {x : K | ∀ k : Fin p, (13 / 10 : ℝ) ≤ dist (T_K^[k.1] x).1 y₀}
  let B : Set K := F ∪ L
  have hF_closed : IsClosed F := isClosed_eq T_K.continuous continuous_id
  have hL_closed : IsClosed L := by
    have heq : L = ⋂ k : Fin p, {x : K | (13 / 10 : ℝ) ≤ dist (T_K^[k.1] x).1 y₀} := by
      ext x; simp [L]
    rw [heq]
    exact isClosed_iInter fun k =>
      isClosed_le continuous_const ((continuous_subtype_val.comp (T_K.continuous.iterate k.1)).dist continuous_const)
  have hB_closed : IsClosed B := hF_closed.union hL_closed
  have hB_inv : ∀ x ∈ B, T_K x ∈ B := by
    intro x hx
    rcases hx with hxF | hxL
    · exact Or.inl (congrArg T_K hxF)
    · refine Or.inr fun k => ?_
      have hmod : T_K^[k.1] (T_K x) = T_K^[(k.1 + 1) % p] x := by
        rw [← Function.iterate_succ_apply, iterate_mod_of_iterate_eq T_K hTp_K]
      rw [hmod]
      exact hxL ⟨(k.1 + 1) % p, Nat.mod_lt _ hp0⟩
  have hF_sub : ∀ x : K, T_K x = x → x ∈ B := fun _ hx => Or.inl hx
  -- Dress averaging map π : K → ℝ^(m+1), descending to πbar : K/G → ℝ^(m+1)
  let π : K → (Fin (m + 1) → ℝ) := fun x => (p : ℝ)⁻¹ • ∑ k : Fin p, (T_K^[k.1] x).1
  have hπ_cont : Continuous π :=
    (continuous_finset_sum Finset.univ fun k _ =>
      continuous_subtype_val.comp (T_K.continuous.iterate k.1)).const_smul (p : ℝ)⁻¹
  have hπ_T : ∀ x : K, π (T_K x) = π x := by
    intro x
    simp only [π]
    congr 1
    have hstep : ∀ k : Fin p, T_K^[k.1] (T_K x) = T_K^[(k.1 + 1) % p] x := fun k => by
      rw [← Function.iterate_succ_apply, iterate_mod_of_iterate_eq T_K hTp_K]
    simp_rw [hstep]
    let e : Fin p ≃ Fin p :=
      { toFun := fun j => ⟨(j.1 + 1) % p, Nat.mod_lt _ hp0⟩
        invFun := fun j => ⟨(j.1 + p - 1) % p, Nat.mod_lt _ hp0⟩
        left_inv := fun j => by
          ext; dsimp
          have ha : (j.1 + 1) % p + p - 1 = (j.1 + 1) % p + (p - 1) := by omega
          have hb : j.1 + 1 + p - 1 = (j.1 + 1) + (p - 1) := by omega
          have h1 : (j.1 + 1) % p + (p - 1) ≡ (j.1 + 1) + (p - 1) [MOD p] :=
            Nat.ModEq.add_right (p - 1) (Nat.mod_modEq _ p)
          change ((j.1 + 1) % p + (p - 1)) % p = ((j.1 + 1) + (p - 1)) % p at h1
          rw [ha, h1, ← hb, show j.1 + 1 + p - 1 = j.1 + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun j => by
          ext; dsimp
          have h1 : (j.1 + p - 1) % p + 1 ≡ (j.1 + p - 1) + 1 [MOD p] :=
            Nat.ModEq.add_right 1 (Nat.mod_modEq _ p)
          change ((j.1 + p - 1) % p + 1) % p = (j.1 + p - 1 + 1) % p at h1
          rw [h1, show j.1 + p - 1 + 1 = j.1 + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hπ_iter : ∀ n : ℕ, ∀ x : K, π (T_K^[n] x) = π x := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', hπ_T, ih]
  let q := orbitProj hp0 T_K hTp_K
  let πbar : OrbitSpace hp0 T_K hTp_K → (Fin (m + 1) → ℝ) :=
    Quotient.lift π (by rintro x y ⟨k, rfl⟩; exact (hπ_iter k.1 x).symm)
  have hπbar_cont : Continuous πbar := hπ_cont.quotient_lift _
  have hπ_dist : ∀ x : K, dist (π x) x.1 ≤ 1 / 10 := by
    intro x
    rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    intro j
    rw [Real.dist_eq]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
    have hrew : π x j - x.1 j = (p : ℝ)⁻¹ * ∑ k : Fin p, ((T_K^[k.1] x).1 j - x.1 j) := by
      simp only [π, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
    have hsum_le : |∑ k : Fin p, ((T_K^[k.1] x).1 j - x.1 j)| ≤ ∑ _k : Fin p, (1 / 10 : ℝ) := by
      calc |∑ k : Fin p, ((T_K^[k.1] x).1 j - x.1 j)|
          ≤ ∑ k : Fin p, |(T_K^[k.1] x).1 j - x.1 j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin p, (1 / 10 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hd := hS_dist x.1 (hK_sub_cb2 x.2) k
            rw [← hTK_val k.1 x] at hd
            have hjd := dist_le_pi_dist (T_K^[k.1] x).1 x.1 j
            rw [Real.dist_eq] at hjd
            linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    calc (p : ℝ)⁻¹ * |∑ k : Fin p, ((T_K^[k.1] x).1 j - x.1 j)|
        ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hp_pos).le
      _ = 1 / 10 := by field_simp
  have hπ_B_avoid : ∀ x ∈ B, π x ≠ y₀ := by
    intro x hx
    rcases hx with hxF | hxL
    · have hfix : ∀ k : ℕ, T_K^[k] x = x := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hxF]
      have hπx : π x = x.1 := by
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        ext j
        simp only [π, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hfix, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hπx]
      intro hxy0
      apply hne_y0
      have hSy0 : S y₀ = y₀ := by
        have h1 : S x.1 = x.1 := congrArg Subtype.val hxF
        rw [hxy0] at h1
        exact h1
      have hT_src : T (ψ.symm y₀) ∈ ψ.source :=
        (hsmall ⟨1, hp.one_lt⟩ y₀ (hcb2_sub_cb3 (Metric.mem_closedBall_self (by norm_num)))).1
      calc T (ψ.symm y₀) = ψ.symm (ψ (T (ψ.symm y₀))) := (ψ.left_inv hT_src).symm
        _ = ψ.symm (S y₀) := rfl
        _ = ψ.symm y₀ := by rw [hSy0]
    · have hd0 : (13 / 10 : ℝ) ≤ dist x.1 y₀ := hxL ⟨0, hp0⟩
      have hdπ := hπ_dist x
      intro heq
      rw [heq] at hdπ
      rw [dist_comm] at hdπ
      linarith
  -- Pull back spernerCocycle (ZMod p) y₀ along πbar to (K/G, B/G)
  let u := spernerCocycle (ZMod p) y₀
  have hu_coc : IsRelCocycle {y₀}ᶜ u := isRelCocycle_spernerCocycle (ZMod p) y₀
  let f₀ : RawCochain (OrbitSpace hp0 T_K hTp_K) (ZMod p) (m + 1) := fun z => u (πbar ∘ z)
  have hf₀_coc : IsRelCocycle (q '' B) f₀ := by
    refine ⟨isAlt_pullback πbar hu_coc.1, ?_, ?_⟩
    · refine vanishesNear_pullback (S := q '' B) (T := {y₀}ᶜ) hπbar_cont ?_ hu_coc.2.1
      rintro _ ⟨x, hxB, rfl⟩
      exact hπ_B_avoid x hxB
    · rw [coboundary_pullback]
      exact vanishesNear_pullback (S := Set.univ) (T := Set.univ) hπbar_cont
        (fun _ _ => Set.mem_univ _) hu_coc.2.2
  -- Apply Smith Theory Degree-(m+1) Surjectivity!
  obtain ⟨β, hβ_coc, hβ_eq⟩ := smith_tau_surjective hK_comp T_K hTp_K hB_closed hB_inv hF_sub hf₀_coc
  -- Restrict everything to the cube Q = {x | ∀ j, |x j - y₀ j| ≤ 8/5} ⊆ K₀ ⊆ K
  let rQ : ℝ := 8 / 5
  have hrQ : 0 < rQ := by norm_num
  let Q : Set (Fin (m + 1) → ℝ) := {x | ∀ j, |x j - y₀ j| ≤ rQ}
  let dQ : Set Q := {x | ∃ j, |x.1 j - y₀ j| = rQ}
  have hQ_eq_cb : Q = Metric.closedBall y₀ rQ := by
    ext x
    simp only [Q, Metric.mem_closedBall, dist_pi_le_iff hrQ.le, Real.dist_eq]
    rfl
  have hQ_comp : IsCompact Q := by rw [hQ_eq_cb]; exact isCompact_closedBall y₀ rQ
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ_comp
  have hdQ_closed : IsClosed dQ := by
    have heq : dQ = ⋃ j : Fin (m + 1), {x : Q | |x.1 j - y₀ j| = rQ} := by ext x; simp [dQ]
    rw [heq]
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_eq (((continuous_apply j).comp continuous_subtype_val).sub continuous_const).abs
        continuous_const
  have hQ_sub_K : Q ⊆ K := by
    rw [hQ_eq_cb]
    exact (Metric.closedBall_subset_closedBall (by norm_num : rQ ≤ 9 / 5)).trans hK0_sub_K
  let iQ : Q → K := fun x => ⟨x.1, hQ_sub_K x.2⟩
  have hiQ_cont : Continuous iQ := continuous_subtype_val.subtype_mk _
  have hdQ_dist : ∀ x ∈ dQ, dist x.1 y₀ = rQ := by
    intro x ⟨j, hj⟩
    apply le_antisymm
    · rw [dist_pi_le_iff hrQ.le]; intro c; rw [Real.dist_eq]; exact x.2 c
    · have h1 := dist_le_pi_dist x.1 y₀ j; rw [Real.dist_eq, hj] at h1; exact h1
  -- Homotopy 1: on (Q, dQ), π ∘ iQ is homotopic to Subtype.val inside (ℝ^(m+1), {y₀}ᶜ)
  have hhom_π : IsRelCoboundary dQ (fun x : Fin (m + 2) → Q =>
      u ((π ∘ iQ) ∘ x) - u (Subtype.val ∘ x)) := by
    let H : Set.Icc (0 : ℝ) 1 × Q → (Fin (m + 1) → ℝ) :=
      fun p => (1 - p.1.1) • p.2.1 + p.1.1 • π (iQ p.2)
    have hH_cont : Continuous H :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((hπ_cont.comp hiQ_cont).comp continuous_snd))
    have hH_bdry : ∀ t : Set.Icc (0 : ℝ) 1, ∀ x ∈ dQ, H (t, x) ∈ ({y₀}ᶜ : Set _) := by
      intro t x hx heq
      have hdt : dist (H (t, x)) x.1 ≤ 1 / 10 := by
        rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        intro j
        rw [Real.dist_eq]
        have hrew : H (t, x) j - x.1 j = t.1 * (π (iQ x) j - x.1 j) := by
          simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew, abs_mul, abs_of_nonneg t.2.1]
        have hd1 : |π (iQ x) j - x.1 j| ≤ 1 / 10 := by
          have := dist_le_pi_dist (π (iQ x)) (iQ x).1 j
          rw [Real.dist_eq] at this
          exact le_trans this (hπ_dist (iQ x))
        have ht1 : t.1 ≤ 1 := t.2.2
        nlinarith [abs_nonneg (π (iQ x) j - x.1 j)]
      rw [heq, dist_comm] at hdt
      have hx_d : dist x.1 y₀ = 8 / 5 := hdQ_dist x hx
      linarith
    have hinv := homotopy_invariance hdQ_closed H hH_cont hH_bdry hu_coc
    have h1 : (fun s : Q => H (⟨1, by norm_num⟩, s)) = π ∘ iQ := by
      funext s; simp [H]
    have h0 : (fun s : Q => H (⟨0, by norm_num⟩, s)) = Subtype.val := by
      funext s; simp [H]
    rwa [h1, h0] at hinv
  -- Homotopy 2: for each k : Fin p, on (Q, dQ), T_K^[k] ∘ iQ is homotopic to iQ inside (K, B)
  have hhom_Tk : ∀ k : Fin p, IsRelCoboundary dQ (fun x : Fin (m + 2) → Q =>
      β ((T_K^[k.1] ∘ iQ) ∘ x) - β (iQ ∘ x)) := by
    intro k
    have hconv_K : ∀ (t : Set.Icc (0 : ℝ) 1) (x : Q),
        (1 - t.1) • x.1 + t.1 • (T_K^[k.1] (iQ x)).1 ∈ K := by
      intro t x
      apply hK0_sub_K
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      intro j
      rw [Real.dist_eq]
      have hrew : ((1 - t.1) • x.1 + t.1 • (T_K^[k.1] (iQ x)).1) j - y₀ j =
          (x.1 j - y₀ j) + t.1 * ((T_K^[k.1] (iQ x)).1 j - x.1 j) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      have h1 : |x.1 j - y₀ j| ≤ 8 / 5 := x.2 j
      have h2 : |(T_K^[k.1] (iQ x)).1 j - x.1 j| < 1 / 10 := by
        have hd := hS_dist (iQ x).1 (hK_sub_cb2 (iQ x).2) k
        rw [← hTK_val k.1 (iQ x)] at hd
        have hjd := dist_le_pi_dist (T_K^[k.1] (iQ x)).1 (iQ x).1 j
        rw [Real.dist_eq] at hjd
        linarith
      have htri := abs_add_le (x.1 j - y₀ j) (t.1 * ((T_K^[k.1] (iQ x)).1 j - x.1 j))
      rw [abs_mul, abs_of_nonneg t.2.1] at htri
      have ht1 : t.1 ≤ 1 := t.2.2
      nlinarith [abs_nonneg ((T_K^[k.1] (iQ x)).1 j - x.1 j)]
    let H : Set.Icc (0 : ℝ) 1 × Q → K :=
      fun p => ⟨(1 - p.1.1) • p.2.1 + p.1.1 • (T_K^[k.1] (iQ p.2)).1, hconv_K p.1 p.2⟩
    have hH_cont : Continuous H :=
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_subtype_val.comp ((T_K.continuous.iterate k.1).comp hiQ_cont)).comp continuous_snd))).subtype_mk _
    have hH_bdry : ∀ t : Set.Icc (0 : ℝ) 1, ∀ x ∈ dQ, H (t, x) ∈ B := by
      intro t x hx
      refine Or.inr fun r => ?_
      have hdx_H : dist (H (t, x)).1 x.1 ≤ 1 / 10 := by
        rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        intro j; rw [Real.dist_eq]
        have hrew : (H (t, x)).1 j - x.1 j = t.1 * ((T_K^[k.1] (iQ x)).1 j - x.1 j) := by
          simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew, abs_mul, abs_of_nonneg t.2.1]
        have h2 : |(T_K^[k.1] (iQ x)).1 j - x.1 j| < 1 / 10 := by
          have hd := hS_dist (iQ x).1 (hK_sub_cb2 (iQ x).2) k
          rw [← hTK_val k.1 (iQ x)] at hd
          have hjd := dist_le_pi_dist (T_K^[k.1] (iQ x)).1 (iQ x).1 j
          rw [Real.dist_eq] at hjd
          linarith
        nlinarith [t.2.2, abs_nonneg ((T_K^[k.1] (iQ x)).1 j - x.1 j)]
      have hH_r : dist (T_K^[r.1] (H (t, x))).1 (H (t, x)).1 < 1 / 10 := by
        rw [hTK_val]
        exact hS_dist (H (t, x)).1 (hK_sub_cb2 (H (t, x)).2) r
      have hx_d : dist x.1 y₀ = 8 / 5 := hdQ_dist x hx
      have htri1 := dist_triangle x.1 (H (t, x)).1 y₀
      rw [dist_comm x.1 (H (t, x)).1] at htri1
      have htri2 := dist_triangle (H (t, x)).1 (T_K^[r.1] (H (t, x))).1 y₀
      rw [dist_comm (H (t, x)).1 (T_K^[r.1] (H (t, x))).1] at htri2
      linarith
    have hinv := homotopy_invariance hdQ_closed H hH_cont hH_bdry hβ_coc
    have h1 : (fun s : Q => H (⟨1, by norm_num⟩, s)) = T_K^[k.1] ∘ iQ := by
      funext s; apply Subtype.ext; simp [H]
    have h0 : (fun s : Q => H (⟨0, by norm_num⟩, s)) = iQ := by
      funext s; apply Subtype.ext; simp [H, iQ]
    rwa [h1, h0] at hinv
  -- Sum hhom_Tk over k : Fin p, use (p : ZMod p) = 0!
  have hsum_cob : IsRelCoboundary dQ (fun x : Fin (m + 2) → Q =>
      ∑ k : Fin p, β ((T_K^[k.1] ∘ iQ) ∘ x)) := by
    have hsum := isRelCoboundary_finset_sum Finset.univ
      (fun (k : Fin p) (x : Fin (m + 2) → Q) => β ((T_K^[k.1] ∘ iQ) ∘ x) - β (iQ ∘ x))
      (fun k _ => hhom_Tk k)
    have hrew : (fun x : Fin (m + 2) → Q =>
        ∑ k : Fin p, (β ((T_K^[k.1] ∘ iQ) ∘ x) - β (iQ ∘ x))) =
        (fun x : Fin (m + 2) → Q => ∑ k : Fin p, β ((T_K^[k.1] ∘ iQ) ∘ x)) := by
      ext x
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul, sub_zero]
    rwa [hrew] at hsum
  -- Combine with hβ_eq pulled back along iQ to deduce u|_Q is a relative coboundary on (Q, dQ)!
  have hvan_Q : VanishesNear Set.univ (fun x : Fin (m + 2) → Q =>
      u ((π ∘ iQ) ∘ x) - ∑ k : Fin p, β ((T_K^[k.1] ∘ iQ) ∘ x)) := by
    have hpb := vanishesNear_pullback (S := Set.univ) (T := Set.univ) hiQ_cont
      (fun _ _ => Set.mem_univ _) hβ_eq
    have heq : (fun x : Fin (m + 2) → Q =>
        u ((π ∘ iQ) ∘ x) - ∑ k : Fin p, β ((T_K^[k.1] ∘ iQ) ∘ x)) =
        (fun x : Fin (m + 2) → Q =>
          ((fun y => f₀ (q ∘ y)) - tauOp p T_K β) (iQ ∘ x)) := by
      ext x
      simp only [Pi.sub_apply, f₀, tauOp, q]
      congr 1
    rwa [heq]
  have hcob_Q : IsRelCoboundary dQ (fun x : Fin (m + 2) → Q => u (Subtype.val ∘ x)) := by
    obtain ⟨g₁, hg₁_alt, hg₁_dQ, hg₁_eq⟩ := hhom_π
    obtain ⟨g₂, hg₂_alt, hg₂_dQ, hg₂_eq⟩ := hsum_cob
    refine ⟨g₂ - g₁, isAlt_sub hg₂_alt hg₁_alt, vanishesNear_sub hg₂_dQ hg₁_dQ, ?_⟩
    have hrew : (fun x : Fin (m + 2) → Q => u (Subtype.val ∘ x)) - coboundary (g₂ - g₁) =
        ((fun x => ∑ k : Fin p, β ((T_K^[k.1] ∘ iQ) ∘ x)) - coboundary g₂) -
        ((fun x => u ((π ∘ iQ) ∘ x) - u (Subtype.val ∘ x)) - coboundary g₁) +
        (fun x => u ((π ∘ iQ) ∘ x) - ∑ k : Fin p, β ((T_K^[k.1] ∘ iQ) ∘ x)) := by
      rw [coboundary_sub]
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hrew]
    exact vanishesNear_add (vanishesNear_sub hg₂_eq hg₁_eq) hvan_Q
  exact sperner_not_coboundary (ZMod p) y₀ hrQ hcob_Q

/-- Helper: from a `ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X` and a point `x₀ : X`,
construct an `OpenPartialHomeomorph X (Fin (m + 1) → ℝ)` sending `x₀ ↦ 0` whose target contains
`Metric.closedBall 0 4`! -/
lemma exists_chart_ball4 {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] (x₀ : X) :
    ∃ ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ),
      x₀ ∈ ψ.source ∧ ψ x₀ = 0 ∧ Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target := by
  let e0 := chartAt (EuclideanSpace ℝ (Fin (m + 1))) x₀
  let toPi : EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ (Fin (m + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph
  let e1 : OpenPartialHomeomorph X (Fin (m + 1) → ℝ) := e0.transHomeomorph toPi
  let shift : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ) := Homeomorph.subRight (e1 x₀)
  let e2 : OpenPartialHomeomorph X (Fin (m + 1) → ℝ) := e1.transHomeomorph shift
  have h0_mem : (0 : Fin (m + 1) → ℝ) ∈ e2.target := by
    have hx0 : x₀ ∈ e0.source := mem_chart_source _ x₀
    have h2 : e2 x₀ ∈ e2.target := e2.map_source hx0
    have he2x0 : e2 x₀ = 0 := by simp [e2, shift]
    rwa [he2x0] at h2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e2.open_target 0 h0_mem
  have hscale_ne : (5 / r : ℝ) ≠ 0 := div_ne_zero (by norm_num) hr.ne'
  let scale : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ) :=
    Homeomorph.smulOfNeZero (5 / r) hscale_ne
  let ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ) := e2.transHomeomorph scale
  refine ⟨ψ, mem_chart_source _ x₀, ?_, ?_⟩
  · simp [ψ, scale, e2, shift]
  · intro y hy
    change scale.symm y ∈ e2.target
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    have hyj : |y j| ≤ 4 := by
      have h1 := dist_le_pi_dist y 0 j
      simp only [Real.dist_eq, Pi.zero_apply, sub_zero] at h1
      exact le_trans h1 (Metric.mem_closedBall.mp hy)
    have hinv : scale.symm y j = (r / 5) * y j := by
      change ((Units.mk0 (5 / r) hscale_ne)⁻¹ : ℝ) * y j = (r / 5) * y j
      simp [Units.val_inv_eq_inv_val, inv_div]
    simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
    rw [hinv, abs_mul, abs_of_pos (by positivity)]
    nlinarith

end NewmanProof
end
namespace HSBridge
open Set Topology

/- All elements of the ambient action sufficiently close to the identity
obey one chart bound uniformly on the compact radius-three ball. -/
set_option maxHeartbeats 800000 in
theorem exists_chart_control {m : ℕ} {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ))
    (h4 : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ g ∈ U, ∀ y ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) 3,
        g • ψ.symm y ∈ ψ.source ∧ dist (ψ (g • ψ.symm y)) y < 1 / 10 := by
  let E := Fin (m + 1) → ℝ
  let f : G × E → X := fun z => z.1 • ψ.symm z.2
  let A : Set (G × E) := Prod.snd ⁻¹' ψ.target
  have hA : IsOpen A := ψ.open_target.preimage continuous_snd
  have hf : ContinuousOn f A :=
    continuous_fst.continuousOn.smul (ψ.continuousOn_symm.comp continuous_snd.continuousOn (fun _ hz => hz))
  let B : Set (G × E) := A ∩ f ⁻¹' ψ.source
  have hB : IsOpen B := hf.isOpen_inter_preimage hA ψ.open_source
  have hψf : ContinuousOn (fun z => ψ (f z)) B :=
    ψ.continuousOn.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)
  let N : Set (G × E) := B ∩ {z | dist (ψ (f z)) z.2 < 1 / 10}
  have hN : IsOpen N := by
    exact (continuous_dist.comp_continuousOn (hψf.prodMk continuous_snd.continuousOn)).isOpen_inter_preimage hB isOpen_Iio
  have h3 : Metric.closedBall (0 : E) 3 ⊆ ψ.target :=
    (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4)).trans h4
  have hprod : ({1} : Set G) ×ˢ Metric.closedBall (0 : E) 3 ⊆ N := by
    rintro ⟨g, y⟩ ⟨hg, hy⟩
    have hg' : g = 1 := hg
    subst g
    have hy' := h3 hy
    refine ⟨⟨hy', ?_⟩, ?_⟩
    · simpa [f] using ψ.map_target hy'
    · simpa [f, ψ.right_inv hy'] using (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨U, V, hu, _, hu1, hv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : E) 3) hN hprod
  refine ⟨U, hu, hu1 rfl, fun g hg y hy => ?_⟩
  have hz : (g, y) ∈ N := hUV (show (g, y) ∈ U ×ˢ V from ⟨hg, hv hy⟩)
  exact ⟨hz.1.2, hz.2⟩

end HSBridge

open scoped Topology
open Set Function

theorem H3Newman : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R2.H1 := by
  intro n H _ _ _ _ _ _
  cases n with
  | zero =>
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) (1 : H)
    have h1 : (1 : H) ∈ e.source := mem_chart_source _ _
    have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton
    refine ⟨e.source, e.open_source.mem_nhds h1, fun z hp hsub => ?_⟩
    have hz : z = 1 :=
      e.injOn (hsub (Subgroup.mem_zpowers z)) h1 (hE.elim _ _)
    subst z
    exact Nat.not_prime_one (by simpa only [orderOf_one] using hp)
  | succ m =>
    obtain ⟨ψ, hsrc, h0, h4⟩ := NewmanProof.exists_chart_ball4 (m := m) (1 : H)
    obtain ⟨U, hU, h1, hsmall⟩ := HSBridge.exists_chart_control (G := H) ψ h4
    refine ⟨U, hU.mem_nhds h1, fun z hp hzU => ?_⟩
    let p : ℕ := orderOf z
    let _ : Fact p.Prime := ⟨hp⟩
    let T : H ≃ₜ H :=
      { toEquiv := MulAction.toPerm z
        continuous_toFun := continuous_const_smul z
        continuous_invFun := continuous_const_smul z⁻¹ }
    have hit : ∀ k : ℕ, ∀ x : H, (T : H → H)^[k] x = (z ^ k) • x := by
      intro k; induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
        rfl
    have hTp : (T : H → H)^[p] = id := by
      funext x
      rw [hit, pow_orderOf_eq_one z, one_smul]
      rfl
    have hloc := NewmanProof.local_newman T hTp ψ h4
      (fun k y hy => by
        rw [hit]
        exact hsmall _ (hzU (Subgroup.npow_mem_zpowers z k.val)) y hy)
    have hzero : (0 : Fin (m + 1) → ℝ) ∈ Metric.ball 0 1 :=
      Metric.mem_ball_self (by norm_num)
    have hback : ψ.symm 0 = 1 := h0 ▸ ψ.left_inv hsrc
    have hfix := hloc 0 hzero
    rw [hback] at hfix
    have hz : z = 1 := by
      change z * 1 = 1 at hfix
      simpa using hfix
    subst z
    exact Nat.not_prime_one (by simpa only [orderOf_one] using hp)
end
