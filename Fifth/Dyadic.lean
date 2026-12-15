module

public import Fifth.Newman

/- Adapted for this modular Lean port by UPerna with OpenAI assistance.
See NOTICE and SOURCES.md for origins and modifications. -/
@[expose] public section

/- Dyadic NSS by fufuminiuno-create, PR #295325. The source list begins in Fifth/Newman.lean. -/
/-
Brouwer and Kakutani fixed-point theorems, adapted from harfe/fixed-point-theorems-lean4,
commit 0684d5803ab318f7c02b0878928bc0cd0d655d9d.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

section

open Classical

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}

def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q

lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}

section simplex_properties

lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties

lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}

section simplex_child

def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}

lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child

section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}

noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}

lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}

lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}

lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}

lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}

lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}

lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}

lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)

lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section

open Classical

section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}

lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}

lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}

lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}

lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}

lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness

section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake

lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}

section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}

def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  all_goals exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }

end induction_step

lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section

open Classical

variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}

theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section

lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}

theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}

lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section

theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end

namespace OMAH5Dim

def c1Subalg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Subalgebra ℝ C(K, ℝ) where
  carrier := {h | ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 q ∧ ∀ y : K, h y = q y}
  mul_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun y => p y * q y, hp.mul hq, fun y => by simp [hpa, hqb]⟩
  add_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun y => p y + q y, hp.add hq, fun y => by simp [hpa, hqb]⟩
  algebraMap_mem' := by
    intro r
    exact ⟨fun _ => r, contDiff_const, fun y => by simp⟩

lemma c1Subalg_sep {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    (c1Subalg K).SeparatesPoints := by
  intro x y hxy
  have hne : (x : EuclideanSpace ℝ (Fin n)) ≠ y := Subtype.coe_ne_coe.mpr hxy
  obtain ⟨i, hi⟩ : ∃ i, (x : EuclideanSpace ℝ (Fin n)) i ≠ (y : EuclideanSpace ℝ (Fin n)) i := by
    by_contra h
    exact hne (PiLp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  let f : C(K, ℝ) := ⟨fun z => (z : EuclideanSpace ℝ (Fin n)) i,
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val⟩
  refine ⟨f, ⟨f, ⟨fun z : EuclideanSpace ℝ (Fin n) => z i, ?_, fun z => rfl⟩, rfl⟩, hi⟩
  exact contDiff_piLp_apply 2

lemma approx_contDiff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : ContinuousOn g K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 Q ∧ ∀ y ∈ K, ‖Q y - g y‖ ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set δ : ℝ := ε / (n + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have key : ∀ i : Fin n, ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 q ∧
      ∀ y ∈ K, |q y - g y i| < δ := by
    intro i
    have hc : Continuous (fun z : K => g z i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hg.domRestrict
    obtain ⟨h, hh⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (c1Subalg K) (c1Subalg_sep K) _ hc δ hδpos
    obtain ⟨q, hq, hqh⟩ := h.2
    refine ⟨q, hq, fun y hy => ?_⟩
    have := hh ⟨y, hy⟩
    rw [Real.norm_eq_abs] at this
    rwa [hqh ⟨y, hy⟩] at this
  choose q hq hqK using key
  refine ⟨fun y => WithLp.toLp 2 (fun i => q i y), ?_, ?_⟩
  · rw [contDiff_piLp 2]
    intro i
    exact hq i
  · intro y hy
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖((fun y => WithLp.toLp 2 (fun i => q i y)) y - g y) i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := hqK i y hy
      have : ‖((fun y => WithLp.toLp 2 (fun i => q i y)) y - g y) i‖ = |q i y - g y i| := by
        simp [Real.norm_eq_abs]
      rw [this]
      have h0 : 0 ≤ |q i y - g y i| := abs_nonneg _
      nlinarith
    have hfin : ∑ _i : Fin n, δ ^ 2 ≤ ε ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have heq : ε = δ * (n + 1) := by
        rw [hδ]; field_simp
      rw [heq]
      nlinarith [sq_nonneg δ, mul_nonneg hn (sq_nonneg δ)]
    calc √(∑ i : Fin n, ‖((fun y => WithLp.toLp 2 (fun i => q i y)) y - g y) i‖ ^ 2)
        ≤ √(ε ^ 2) := Real.sqrt_le_sqrt (hsum.trans hfin)
      _ = ε := Real.sqrt_sq hε.le

lemma exists_small_not_mem_image {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hQ : ContDiff ℝ 1 Q)
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : (π : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ ε ∧ ∀ y, Q (π y) ≠ c := by
  classical
  have hF : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivWithinAt (fun y => Q (π y)) ((fderiv ℝ Q (π y)).comp π) Set.univ y := by
    intro y _
    exact (((hQ.differentiable (by norm_num)) (π y)).hasFDerivAt.comp y
      π.hasFDerivAt).hasFDerivWithinAt
  have hD : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ((fderiv ℝ Q (π y)).comp π).det = 0 := by
    intro y _
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdet,
      mul_zero]
  have h0 : MeasureTheory.volume ((fun y => Q (π y)) '' Set.univ) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      MeasureTheory.volume hF hD
  by_contra hcon
  push Not at hcon
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      (fun y => Q (π y)) '' Set.univ := by
    intro c hc
    obtain ⟨y, hy⟩ := hcon c (mem_closedBall_zero_iff.mp hc)
    exact ⟨y, Set.mem_univ y, hy⟩
  have hpos := Metric.measure_closedBall_pos MeasureTheory.volume
    (0 : EuclideanSpace ℝ (Fin n)) hε
  have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [h0] at this
  exact (lt_irrefl _ (lt_of_lt_of_le hpos this))

lemma stable_zero {n : ℕ}
    (f Gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hG : ContinuousOn Gt (f '' Metric.closedBall 0 1))
    (hclose : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Gt (f x) - x‖ ≤ 1) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, Gt (f x) = 0 := by
  have hcont : ContinuousOn (fun x => x - Gt (f x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    continuousOn_id.sub (hG.comp hf (Set.mapsTo_image f _))
  have hmaps : Set.MapsTo (fun x => x - Gt (f x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
    exact hclose x hx
  let h : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨hmaps.restrict _ _ _, hcont.mapsToRestrict hmaps⟩
  obtain ⟨⟨x, hx⟩, hfix⟩ := brouwer_fixed_point _ (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ h
  refine ⟨x, hx, ?_⟩
  have := congrArg Subtype.val hfix
  simpa [h, Set.MapsTo.restrict, Subtype.map] using this

lemma exists_left_inverse {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hinj : Set.InjOn f (Metric.closedBall 0 1)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (f '' Metric.closedBall 0 1) ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (f x) = x := by
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hB
  refine ⟨Function.invFunOn f B, ?_, fun x hx => hinj.leftInvOn_invFunOn hx⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ B), ?_, ?_⟩
  · exact ((isCompact_closedBall 0 1).inter_left ht).image_of_continuousOn
      (hf.mono Set.inter_subset_right) |>.isClosed
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
      rw [hinj.leftInvOn_invFunOn hx] at hy
      exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
      refine ⟨?_, ⟨x, hx, rfl⟩⟩
      rw [hinj.leftInvOn_invFunOn hx]
      exact hxt

lemma no_inj_into_singular {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hinj : Set.InjOn f (Metric.closedBall 0 1))
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : (π : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = 0)
    (hπ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, π (f x) = f x) : False := by
  obtain ⟨g, hgc, hg⟩ := exists_left_inverse f hf hinj
  have hK : IsCompact (f '' Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hf
  obtain ⟨Q, hQ, hQg⟩ := approx_contDiff _ hK g hgc (1 / 2) (by norm_num)
  obtain ⟨c, hc, hcne⟩ := exists_small_not_mem_image Q hQ π hdet (1 / 2) (by norm_num)
  obtain ⟨x, hx, hzero⟩ := stable_zero f (fun y => Q y - c) hf
    ((hQ.continuous.sub continuous_const).continuousOn) (by
      intro x hx
      have h1 := hQg (f x) ⟨x, hx, rfl⟩
      rw [hg x hx] at h1
      have h2 : Q (f x) - c - x = (Q (f x) - x) - c := by abel
      show ‖Q (f x) - c - x‖ ≤ 1
      rw [h2]
      calc ‖(Q (f x) - x) - c‖ ≤ ‖Q (f x) - x‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 hc
        _ = 1 := by norm_num)
  refine hcne (f x) ?_
  rw [hπ x hx]
  exact sub_eq_zero.mp hzero

def padL (m k : ℕ) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun y := WithLp.toLp 2 (fun i => if h : (i : ℕ) < m then y ⟨i, h⟩ else 0)
  map_add' a b := by
    ext i
    by_cases h : (i : ℕ) < m <;> simp [h]
  map_smul' c a := by
    ext i
    by_cases h : (i : ℕ) < m <;> simp [h]

def truncL {m k : ℕ} (hmk : m ≤ k) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun j => x (Fin.castLE hmk j))
  map_add' a b := by
    ext j
    simp
  map_smul' c a := by
    ext j
    simp

lemma trunc_pad {m k : ℕ} (hmk : m ≤ k) (y : EuclideanSpace ℝ (Fin m)) :
    truncL hmk (padL m k y) = y := by
  ext j
  simp [truncL, padL]

end OMAH5Dim
namespace OMAIDom

open Metric Set OMAH5Dim

/-- Uniform continuity on a compact set, in the form used below. -/
lemma uc_quarter {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG : Continuous G) (L : Set (EuclideanSpace ℝ (Fin n))) (hL : IsCompact L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ y ∈ L, ∀ y' ∈ L, dist y y' ≤ ε → ‖G y - G y'‖ ≤ 1 / 4 := by
  have hu := hL.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδu⟩ := hu (1 / 4) (by norm_num)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun y hy y' hy' hd => ?_⟩
  have h1 : dist y y' < δ := by
    have := min_le_left (δ / 2) 1
    linarith
  have := hδu y hy y' hy' h1
  rw [dist_eq_norm] at this
  exact this.le

section Phi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma phi_far (c y : V) (ε : ℝ) (hε : 0 < ε) (h : ε ≤ ‖y - c‖) :
    c + (max (ε / ‖y - c‖) 1) • (y - c) = y := by
  have hr : 0 < ‖y - c‖ := lt_of_lt_of_le hε h
  have : ε / ‖y - c‖ ≤ 1 := (div_le_one hr).2 h
  rw [max_eq_right this, one_smul]
  abel

lemma phi_near_sphere (c y : V) (ε : ℝ) (h0 : 0 < ‖y - c‖) (h : ‖y - c‖ < ε) :
    c + (max (ε / ‖y - c‖) 1) • (y - c) ∈ sphere c ε := by
  have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div h0).2 h.le
  have hε : 0 < ε := lt_trans h0 h
  rw [max_eq_left h1, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_cancel₀ _ h0.ne']

lemma phi_near_dist (c y : V) (ε : ℝ) (h0 : 0 < ‖y - c‖) (h : ‖y - c‖ < ε) :
    dist (c + (max (ε / ‖y - c‖) 1) • (y - c)) y ≤ ε := by
  have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div h0).2 h.le
  rw [max_eq_left h1, dist_eq_norm]
  have heq : c + (ε / ‖y - c‖) • (y - c) - y = (ε / ‖y - c‖ - 1) • (y - c) := by
    rw [sub_smul, one_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), sub_mul,
    div_mul_cancel₀ _ h0.ne', one_mul]
  linarith

end Phi

/-- A point of the closed ball around 0 of radius `r` is missed by a set of measure zero. -/
lemma exists_small_not_mem {n : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasureTheory.volume S = 0) (r : ℝ) (hr : 0 < r) :
    ∃ δ : EuclideanSpace ℝ (Fin n), ‖δ‖ ≤ r ∧ δ ∉ S := by
  by_contra hcon
  push Not at hcon
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ S := fun d hd =>
    hcon d (mem_closedBall_zero_iff.mp hd)
  have hpos := Metric.measure_closedBall_pos MeasureTheory.volume
    (0 : EuclideanSpace ℝ (Fin n)) hr
  have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hS] at this
  exact lt_irrefl _ (lt_of_lt_of_le hpos this)

/-- **Invariance of domain, local form.** A continuous injection of the closed unit ball of `ℝⁿ`
into `ℝⁿ` maps the centre to an interior point of the image. -/
theorem mem_interior_image {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1)) :
    f 0 ∈ interior (f '' closedBall 0 1) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hK : f '' closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
      ext y
      simp only [mem_image, mem_univ, iff_true]
      exact ⟨0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩
    rw [hK, interior_univ]
    trivial
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hB
  set K := f '' B with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 1).image_of_continuousOn hf
  obtain ⟨g, hgc, hg⟩ := exists_left_inverse f hf hinj
  have hgzero : ∀ y ∈ K, g y = 0 → y = f 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    rw [hg x hx] at h0
    rw [h0]
  -- Tietze extension of `g`
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (X := EuclideanSpace ℝ (Fin n))
    hK.isClosed ⟨K.domRestrict g, hgc.domRestrict⟩
  have hGK : ∀ y ∈ K, G y = g y := by
    intro y hy
    exact DFunLike.congr_fun hG ⟨y, hy⟩
  set L := cthickening 1 K with hLdef
  have hL : IsCompact L := hK.cthickening
  have hKL : K ⊆ L := self_subset_cthickening K
  obtain ⟨ε, hε, hε1, hεu⟩ := uc_quarter G G.continuous L hL
  by_contra hint
  have hnot : ¬ ball (f 0) ε ⊆ K := fun h =>
    hint (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, hε, h⟩))
  obtain ⟨c, hcb, hcK⟩ := not_subset.1 hnot
  have hc0 : ‖f 0 - c‖ < ε := by
    rw [mem_ball, dist_eq_norm] at hcb
    rwa [norm_sub_rev]
  have hyc : ∀ y ∈ K, 0 < ‖y - c‖ := fun y hy =>
    norm_pos_iff.2 (sub_ne_zero.2 (ne_of_mem_of_not_mem hy hcK))
  -- lower bound for `g` away from `c`
  set S1 := K ∩ {y | ε ≤ ‖y - c‖} with hS1
  have hS1c : IsCompact S1 :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨κ, hκ, hκS⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ y ∈ S1, κ ≤ ‖g y‖ := by
    rcases S1.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    obtain ⟨y0, hy0, hmin⟩ := hS1c.exists_isMinOn hne (hgc.norm.mono inter_subset_left)
    refine ⟨‖g y0‖, ?_, fun y hy => hmin hy⟩
    refine norm_pos_iff.2 fun h0 => ?_
    have := hgzero y0 hy0.1 h0
    have h2 : ε ≤ ‖y0 - c‖ := hy0.2
    rw [this] at h2
    linarith
  set η := min (1 / 4 : ℝ) (κ / 3) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ κ / 3 := min_le_right _ _
  obtain ⟨P, hP, hPG⟩ := approx_contDiff L hL G G.continuous.continuousOn η hηpos
  have hnull : MeasureTheory.volume (P '' sphere c ε) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      MeasureTheory.volume (hP.differentiable (by norm_num)).differentiableOn
      (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume c ε)
  obtain ⟨δ, hδ, hδS⟩ := exists_small_not_mem _ hnull η hηpos
  -- the perturbed map
  set Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => c + (max (ε / ‖y - c‖) 1) • (y - c) with hΦ
  set Gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => P (Φ y) - δ with hGt
  have hΦc : ContinuousOn Φ K := by
    have h1 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => ε / ‖y - c‖) K :=
      continuousOn_const.div (continuous_id.sub continuous_const).norm.continuousOn
        (fun y hy => (hyc y hy).ne')
    have h2 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => max (ε / ‖y - c‖) 1) K :=
      continuous_max.comp_continuousOn (h1.prodMk continuousOn_const)
    exact continuousOn_const.add (h2.smul
      (continuous_id.sub continuous_const).continuousOn)
  have hGtc : ContinuousOn Gt K :=
    (hP.continuous.comp_continuousOn hΦc).sub continuousOn_const
  have hclose : ∀ x ∈ B, ‖Gt (f x) - x‖ ≤ 1 := by
    intro x hx
    have hyK : f x ∈ K := ⟨x, hx, rfl⟩
    have hx' : x = G (f x) := by rw [hGK _ hyK, hg x hx]
    rcases le_or_gt ε ‖f x - c‖ with hfar | hnear
    · have hΦy : Φ (f x) = f x := phi_far c (f x) ε hε hfar
      have hPy := hPG (f x) (hKL hyK)
      have heq : Gt (f x) - x = (P (f x) - G (f x)) - δ := by
        simp only [hGt, hΦy]
        rw [← hx']
        abel
      rw [heq]
      calc ‖(P (f x) - G (f x)) - δ‖ ≤ ‖P (f x) - G (f x)‖ + ‖δ‖ := norm_sub_le _ _
        _ ≤ η + η := add_le_add hPy hδ
        _ ≤ 1 := by linarith
    · have hd : dist (Φ (f x)) (f x) ≤ ε := phi_near_dist c (f x) ε (hyc _ hyK) hnear
      have hΦL : Φ (f x) ∈ L := mem_cthickening_of_dist_le _ (f x) 1 K hyK (hd.trans hε1)
      have hP1 := hPG (Φ (f x)) hΦL
      have hG1 := hεu (Φ (f x)) hΦL (f x) (hKL hyK) hd
      have heq : Gt (f x) - x =
          (P (Φ (f x)) - G (Φ (f x))) + (G (Φ (f x)) - G (f x)) - δ := by
        simp only [hGt]
        rw [← hx']
        abel
      rw [heq]
      calc ‖(P (Φ (f x)) - G (Φ (f x))) + (G (Φ (f x)) - G (f x)) - δ‖
          ≤ ‖(P (Φ (f x)) - G (Φ (f x))) + (G (Φ (f x)) - G (f x))‖ + ‖δ‖ := norm_sub_le _ _
        _ ≤ (‖P (Φ (f x)) - G (Φ (f x))‖ + ‖G (Φ (f x)) - G (f x)‖) + ‖δ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (η + 1 / 4) + η := add_le_add (add_le_add hP1 hG1) hδ
        _ ≤ 1 := by linarith
  obtain ⟨x, hx, hzero⟩ := stable_zero f Gt hf hGtc hclose
  have hyK : f x ∈ K := ⟨x, hx, rfl⟩
  have hPδ : P (Φ (f x)) = δ := sub_eq_zero.mp hzero
  rcases le_or_gt ε ‖f x - c‖ with hfar | hnear
  · have hΦy : Φ (f x) = f x := phi_far c (f x) ε hε hfar
    rw [hΦy] at hPδ
    have h1 := hκS (f x) ⟨hyK, hfar⟩
    have h2 := hPG (f x) (hKL hyK)
    rw [hGK _ hyK, hPδ] at h2
    have h3 : ‖g (f x)‖ ≤ ‖δ‖ + ‖δ - g (f x)‖ := by
      have := norm_sub_le δ (δ - g (f x))
      simpa using this
    linarith
  · exact hδS ⟨Φ (f x), phi_near_sphere c (f x) ε (hyc _ hyK) hnear, hPδ⟩

/-- **Invariance of domain.** A continuous injection of an open subset of `ℝⁿ` into `ℝⁿ` has
open image. -/
theorem isOpen_image {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ z, h z = x + (r / 2) • z := ⟨fun z => x + (r / 2) • z, fun _ => rfl⟩
  have hhc : Continuous h := by
    have : h = fun z => x + (r / 2) • z := funext hh
    rw [this]
    fun_prop
  have hmaps : MapsTo h (closedBall 0 1) U := by
    intro z hz
    apply hball
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_iff_norm, hh, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr2]
    nlinarith
  have hfc : ContinuousOn (f ∘ h) (closedBall 0 1) :=
    hf.comp hhc.continuousOn hmaps
  have hfi : InjOn (f ∘ h) (closedBall 0 1) := by
    intro a ha b hb hab
    have h1 := hinj (hmaps ha) (hmaps hb) hab
    rw [hh, hh, add_right_inj] at h1
    exact smul_right_injective _ hr2.ne' h1
  have hmem := mem_interior_image (f ∘ h) hfc hfi
  have h0 : (f ∘ h) 0 = f x := by
    rw [Function.comp_apply, hh, smul_zero, add_zero]
  rw [h0, mem_interior_iff_mem_nhds] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨h z, hmaps hz, rfl⟩

/-- A clopen set that meets every connected component is everything. -/
theorem clopen_eq_univ {X : Type*} [TopologicalSpace X] (s : Set X) (hs : IsClopen s)
    (hmeet : ∀ b : X, (connectedComponent b ∩ s).Nonempty) : s = univ := by
  refine eq_univ_of_forall fun b => ?_
  obtain ⟨y, hyb, hys⟩ := hmeet b
  have hcc : connectedComponent b = connectedComponent y := connectedComponent_eq hyb
  exact hs.connectedComponent_subset hys (hcc ▸ mem_connectedComponent)

/-- **Invariance of domain for charted spaces.** A continuous injection between spaces charted on
`ℝⁿ` (same `n`) is an open map. -/
theorem isOpenMap_of_charted {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    (φ : A → B) (hφ : Continuous φ) (hinj : Function.Injective φ) : IsOpenMap φ := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  set eA := chartAt (EuclideanSpace ℝ (Fin n)) a with heA
  set eB := chartAt (EuclideanSpace ℝ (Fin n)) (φ a) with heB
  set W := U ∩ eA.source ∩ φ ⁻¹' eB.source with hWdef
  have hW : IsOpen W := (hU.inter eA.open_source).inter (eB.open_source.preimage hφ)
  have haW : a ∈ W := ⟨⟨ha, mem_chart_source _ a⟩, mem_chart_source _ (φ a)⟩
  have hV : IsOpen (eA '' W) := eA.isOpen_image_of_subset_source hW (fun x hx => hx.1.2)
  have hVt : eA '' W ⊆ eA.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact eA.map_source hx.1.2
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ y, F y = eB (φ (eA.symm y)) := ⟨fun y => eB (φ (eA.symm y)), fun _ => rfl⟩
  have hFeq : F = fun y => eB (φ (eA.symm y)) := funext hF
  have hFW : ∀ x ∈ W, F (eA x) = eB (φ x) := fun x hx => by rw [hF, eA.left_inv hx.1.2]
  have hmaps : MapsTo (fun y => φ (eA.symm y)) (eA '' W) eB.source := by
    rintro _ ⟨x, hx, rfl⟩
    show φ (eA.symm (eA x)) ∈ eB.source
    rw [eA.left_inv hx.1.2]
    exact hx.2
  have hFc : ContinuousOn F (eA '' W) := by
    rw [hFeq]
    exact eB.continuousOn.comp (hφ.comp_continuousOn (eA.continuousOn_symm.mono hVt)) hmaps
  have hFi : InjOn F (eA '' W) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hFW x hx, hFW x' hx'] at h
    rw [hinj (eB.injOn hx.2 hx'.2 h)]
  have hFV : IsOpen (F '' (eA '' W)) := isOpen_image F _ hV hFc hFi
  have hFt : F '' (eA '' W) ⊆ eB.target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hFW x hx]
    exact eB.map_source hx.2
  have hO : IsOpen (eB.symm '' (F '' (eA '' W))) := eB.isOpen_image_symm_of_subset_target hFV hFt
  have hsub : eB.symm '' (F '' (eA '' W)) ⊆ φ '' U := by
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    rw [hFW x hx, eB.left_inv hx.2]
    exact ⟨x, hx.1.1, rfl⟩
  have hmem : φ a ∈ eB.symm '' (F '' (eA '' W)) :=
    ⟨F (eA a), ⟨eA a, ⟨a, haW, rfl⟩, rfl⟩, by rw [hFW a haW, eB.left_inv haW.2]⟩
  exact Filter.mem_of_superset (hO.mem_nhds hmem) hsub

/-- A space charted on a first-countable space is first countable (needed to turn a sequential
closed-graph hypothesis into closedness of the image). -/
theorem firstCountable_of_charted {H M : Type*} [TopologicalSpace H] [FirstCountableTopology H]
    [TopologicalSpace M] [ChartedSpace H M] : FirstCountableTopology M := by
  refine ⟨fun x => ?_⟩
  have hx := mem_chart_source H x
  have h := (chartAt H x).symm.map_nhds_eq ((chartAt H x).map_source hx)
  rw [(chartAt H x).left_inv hx] at h
  rw [← h]
  infer_instance

/-- **Alexandrov's mapping lemma** (core form). `φ : A → B` between spaces charted on `ℝⁿ`, every
connected component of `B` meets the image, `φ` injective and continuous, and the image is
sequentially closed (the closed-graph hypothesis without its subsequence part). Then `φ` is onto. -/
theorem alexandrov {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    (φ : A → B) (hcomp : ∀ b : B, ∃ a : A, φ a ∈ connectedComponent b)
    (hinj : Function.Injective φ) (hφ : Continuous φ)
    (hseq : ∀ (u : ℕ → A) (b : B),
      Filter.Tendsto (fun j => φ (u j)) Filter.atTop (nhds b) → ∃ a, φ a = b) :
    Function.Surjective φ := by
  have : FirstCountableTopology B := firstCountable_of_charted (H := EuclideanSpace ℝ (Fin n))
  have hcl : IsClosed (range φ) := by
    rw [← closure_subset_iff_isClosed]
    intro b hb
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hb
    choose a ha using hu
    have hfu : (fun j => φ (a j)) = u := funext ha
    obtain ⟨a0, h0⟩ := hseq a b (by rw [hfu]; exact hlim)
    exact ⟨a0, h0⟩
  have hop : IsOpen (range φ) := by
    rw [← image_univ]
    exact isOpenMap_of_charted (n := n) φ hφ hinj _ isOpen_univ
  have huniv := clopen_eq_univ (range φ) ⟨hcl, hop⟩ (fun b => by
    obtain ⟨a, ha⟩ := hcomp b
    exact ⟨φ a, ha, a, rfl⟩)
  exact range_eq_univ.1 huniv

/-- The same with the closed-graph hypothesis exactly as in the source (limit point attained and a
convergent subsequence of preimages). -/
theorem alexandrov_source {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    (φ : A → B) (hcomp : ∀ b : B, ∃ a : A, φ a ∈ connectedComponent b)
    (hinj : Function.Injective φ) (hφ : Continuous φ)
    (hgraph : ∀ (u : ℕ → A) (b : B),
      Filter.Tendsto (fun j => φ (u j)) Filter.atTop (nhds b) →
        ∃ a, φ a = b ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          Filter.Tendsto (fun m => u (ψ m)) Filter.atTop (nhds a)) :
    Function.Surjective φ :=
  alexandrov (n := n) φ hcomp hinj hφ fun u b h => (hgraph u b h).imp fun _ ha => ha.1

end OMAIDom

/-! ## Compact group representations -/
section
noncomputable section
namespace H3Rep
open Function Set Filter Topology MeasureTheory

open InnerProductSpace
open scoped ComplexInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma spectrum_piece [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (R : G → E →ₗᵢ[ℂ] E) (ho : ∀ x, R 1 x = x)
    (hm : ∀ g h x, R (g*h) x = R g (R h x)) (hc : ∀ x, Continuous fun g => R g x)
    (a : G) (u : E) (hn : R a u ≠ u) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ W ≠ ⊥ ∧ (∀ g, ∀ x ∈ W, R g x ∈ W) ∧
      ∀ x ∈ W, x ≠ 0 → ∃ g, R (g*a*g⁻¹) x ≠ x := by
  let w := R a u - u
  let v (g : G) := R g w
  have hv : Continuous v := hc w
  let A := fun g => rankOne ℂ (v g) (v g)
  have hA : Continuous A := ((rankOne ℂ (E := E) (F := E)).flip.continuous.comp hv).clm_apply hv
  have hi : Integrable A μ := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T := ∫ g, A g ∂μ
  have ht : IsCompactOperator T := by
    let M := compactOperator (RingHom.id ℂ) E E
    have hclosed : IsClosed (M : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
    change T ∈ M
    refine (M.restrictScalars ℝ).convex.integral_mem hclosed (Eventually.of_forall fun g => ?_) hi
    have h : IsCompactOperator (id : ℂ → ℂ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    exact (h.comp_clm (innerSL ℂ (v g))).clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight (v g))
  have htapp (x : E) : T x = ∫ g, ⟪v g, x⟫ • v g ∂μ := by
    rw [ContinuousLinearMap.integral_apply hi]
    simp [A, rankOne_apply]
  have hint (x : E) : Integrable (fun g => ⟪v g, x⟫ • v g) μ :=
    ((hv.inner continuous_const).smul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (x y : E) : ⟪y, T x⟫ = ∫ g, ⟪v g, x⟫ * ⟪y, v g⟫ ∂μ := by
    rw [htapp, ← integral_inner (hint x)]
    simp only [inner_smul_right]
  have hs : T.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫ = ⟪x,T y⟫
    rw [← inner_conj_symm, hp, hp, ← integral_conj]
    simp_rw [map_mul, inner_conj_symm]
    simp only [mul_comm]
  have htne : T ≠ 0 := by
    intro h
    have hpos : 0 < ∫ g, ‖⟪w, v g⟫‖ ^ 2 ∂μ := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := 1)
      · fun_prop
      · exact (show Continuous fun g => ‖⟪w, v g⟫‖ ^ 2 by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact fun g => sq_nonneg _
      · simp [v,ho,show w ≠ 0 from sub_ne_zero.mpr hn]
    have hvv := hp w w
    rw [h] at hvv
    simp only [ContinuousLinearMap.zero_apply,inner_zero_right] at hvv
    apply hpos.ne'
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal, hvv]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    dsimp only
    rw [← inner_conj_symm (𝕜 := ℂ) (v g) w, RCLike.conj_mul, Complex.ofReal_pow]
    rfl
  obtain ⟨r,hr,hr0⟩ : ∃ r, Module.End.HasEigenvalue T.toLinearMap r ∧ r ≠ 0 := by
    by_contra! h
    exact htne ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ht hs).mp h)
  refine ⟨Module.End.eigenspace T.toLinearMap r,
    ContinuousLinearMap.finite_dimensional_eigenspace ht r hr0, hr, ?_, ?_⟩
  · intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change T (R g x) = _
    change T x = _ at hx
    have he : R g (T x) = r • R g x := by rw [hx, map_smul]
    rw [← he, htapp, htapp]
    change _ = (R g).toContinuousLinearMap _
    rw [← (R g).toContinuousLinearMap.integral_comp_comm (hint x)]
    rw [← integral_mul_left_eq_self (μ := μ) (fun h => ⟪v h, R g x⟫ • v h) g]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    have hv' : v (g*h) = R g (v h) := hm g h w
    dsimp only
    rw [hv', LinearIsometry.inner_map_map, map_smul]
    rfl
  · intro x hx hne
    by_contra! hf
    have hzero (g : G) : ⟪v g, x⟫ = 0 := by
      have hfix := hf g
      have h' := (R (g*a*g⁻¹)).inner_map_map (R g u) x
      rw [hfix, ← hm, inv_mul_cancel_right, hm] at h'
      change ⟪R g (R a u - u), x⟫ = 0
      rw [map_sub, inner_sub_left, h',sub_self]
    have htx : T x = 0 := by simp [htapp, hzero]
    have he : T x = r • x := Module.End.mem_eigenspace_iff.mp hx
    exact hne ((smul_eq_zero.mp (he.symm.trans htx)).resolve_left hr0)


lemma rep (a : G) (ha : a ≠ 1) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V)
      (_ : Nontrivial V) (F : G →* (V →L[ℂ] V)), Continuous F ∧
        (∀ b x, ‖F b x‖ = ‖x‖) ∧ ∀ x : V, x ≠ 0 → ∃ g, F (g*a*g⁻¹) x ≠ x := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let R (g : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)
  have ho (x : Lp ℂ 2 μ) : R 1 x = x := by
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (1 : G)⁻¹) x = x
    simp only [inv_one,one_mul]; exact Lp.compMeasurePreserving_id_apply x
  have hm (g h : G) (x : Lp ℂ 2 μ) : R (g*h) x = R g (R h x) := by
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (g*h)⁻¹) x =
      Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹)
        (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ h⁻¹) x)
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp only [mul_inv_rev, Function.comp_def, mul_assoc]
  have hc (x : Lp ℂ 2 μ) : Continuous fun g => R g x := by
    let l (g : G) : C(G,G) := ⟨fun y => g⁻¹*y, by fun_prop⟩
    have hl : Continuous l := ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun p : G × G => p.1⁻¹ * p.2)
      fun_prop)
    exact (continuous_const (y := x)).compMeasurePreservingLp hl
      (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num)
  obtain ⟨f,hf1,hfa,_,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := 1)) (isClosed_singleton (x := a)) (by simp [Ne.symm ha])
  let fC : C(G,ℂ) := ⟨fun x => f x, by fun_prop⟩
  let u := ContinuousMap.toLp 2 μ ℂ fC
  have hn : R a u ≠ u := by
    intro he
    have he' : (fun x => fC (a⁻¹*x)) =ᵐ[μ] fC := by
      have hu : (u : G → ℂ) =ᵐ[μ] fC := ContinuousMap.coeFn_toLp μ fC
      have hl := measurePreserving_mul_left μ a⁻¹
      have hp : (R a u : G → ℂ) =ᵐ[μ] u ∘ (fun x => a⁻¹*x) :=
        Lp.coeFn_compMeasurePreserving u hl
      rw [he] at hp
      exact ((hl.quasiMeasurePreserving.ae_eq_comp hu).symm.trans hp.symm).trans hu
    have heq := ((show Continuous (fun x => fC (a⁻¹*x)) by fun_prop).ae_eq_iff_eq (μ := μ) fC.continuous).mp he'
    have he1 : f 1 = 1 := hf1 (mem_singleton _)
    have he0 : f a = 0 := hfa (mem_singleton _)
    simpa [fC,he1,he0] using congrFun heq a
  obtain ⟨W,hW,hne',hR,hne⟩ := spectrum_piece μ R ho hm hc a u hn
  let L (b : G) : W →L[ℂ] W :=
    (((R b).toContinuousLinearMap).comp W.subtypeL).codRestrict W (fun z => hR b z z.2)
  have hL : Continuous L := continuous_clm_apply.mpr fun z =>
    (hc (z : Lp ℂ 2 μ)).subtype_mk _
  have h1 : L 1 = 1 := by apply ContinuousLinearMap.ext; intro z; exact Subtype.ext (ho z)

  have hmul (b c : G) : L (b*c) = L b * L c := by
    apply ContinuousLinearMap.ext; intro z; exact Subtype.ext (hm b c z)
  have hnt : Nontrivial W := by
    by_contra! h
    have hWb : W = ⊥ := le_bot_iff.mp fun x hx =>
      show x = 0 from congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : W) 0)
    exact hne' hWb
  refine ⟨W, inferInstance, inferInstance, hW, hnt, ⟨⟨L,h1⟩,hmul⟩,hL,
    fun b z => (R b).norm_map z,?_⟩
  intro z hz
  obtain ⟨g,hg⟩ := hne z z.2 (fun h => hz (Subtype.ext h))
  exact ⟨g,fun h => hg (congrArg Subtype.val h)⟩
end H3Rep
end
end

/-! ## Separation by characters -/
section
open Set Topology Function Module
noncomputable section
namespace H3Rep

lemma simultaneous {G V : Type} [CommGroup G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (F : G →* (V →L[ℂ] V)) :
    ∃ v : V, v ≠ 0 ∧ ∀ b, ∃ c : ℂ, F b v = c • v := by
  classical
  let P (W : Submodule ℂ V) := W ≠ ⊥ ∧ ∀ b, ∀ x ∈ W, F b x ∈ W
  have hex : ∃ n : ℕ, ∃ W, P W ∧ finrank ℂ W = n :=
    ⟨_,⊤,⟨top_ne_bot,by simp⟩,rfl⟩
  obtain ⟨W,⟨hne,hW⟩,hd⟩ := Nat.find_spec hex
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff W).mp hne
  refine ⟨v,hv0,fun b => ?_⟩
  let L : End ℂ W := (F b).toLinearMap.restrict (hW b)
  obtain ⟨c,hc⟩ := L.exists_eigenvalue
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  let U := W ⊓ End.eigenspace (F b).toLinearMap c
  have hU : P U := by
    constructor
    · exact (Submodule.ne_bot_iff U).mpr ⟨y,⟨y.2,End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val hy.apply_eq_smul)⟩,fun hh => hy.2 (Subtype.ext hh)⟩
    · intro a x hx
      refine ⟨hW a x hx.1,End.mem_eigenspace_iff.mpr ?_⟩
      have hx' : F b x = c • x := End.mem_eigenspace_iff.mp hx.2
      change F b (F a x) = _
      have hba : F b * F a = F a * F b := by rw [← map_mul, mul_comm, map_mul]
      change (F b * F a) x = _
      rw [hba]
      change F a (F b x) = _
      rw [hx',map_smul]
  have he : U = W := Submodule.eq_of_le_of_finrank_le inf_le_left
    (hd.trans_le (Nat.find_min' hex ⟨U,hU,rfl⟩))
  exact ⟨c,End.mem_eigenspace_iff.mp (show v ∈ U from he.symm ▸ hv).2⟩

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
lemma char_sep (a : G) (ha : a ≠ 1) : ∃ χ : PontryaginDual G, χ a ≠ 1 := by
  obtain ⟨V,i,j,k,l,F,hc,hn,hf⟩ := rep a ha
  obtain ⟨v,hv,h⟩ := simultaneous F
  choose c hcv using h
  have hc1 (b : G) : ‖c b‖ = 1 := by
    have h' := hn b v
    rw [hcv, norm_smul] at h'
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (by rwa [one_mul])
  let χ : G → Circle := fun b => ⟨c b, by change c b ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using hc1 b⟩
  have hm : ∀ a b, χ (a*b) = χ a * χ b := by
    intro x y
    apply Subtype.ext
    change c (x*y) = c x * c y
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hcv, map_mul, mul_comm (c x), mul_smul]
    change F x (F y v) = _
    rw [hcv, map_smul,hcv]
  have h1 : χ 1 = 1 := by simpa using (hm 1 1).symm
  have hcc : Continuous χ := by
    let e : Circle → V := fun z => (z : ℂ) • v
    have he : Continuous e := continuous_subtype_val.smul continuous_const
    apply (he.isClosedEmbedding (fun _ _ h' => Subtype.ext (smul_left_injective ℂ hv h'))).isEmbedding.continuous_iff.mpr
    have heq : e ∘ χ = fun b => F b v := funext fun b => (hcv b).symm
    rw [heq]
    exact hc.clm_apply continuous_const
  refine ⟨⟨⟨⟨χ,h1⟩,hm⟩,hcc⟩,?_⟩
  intro he
  have hca : c a = 1 := congrArg Subtype.val (show χ a = 1 from he)
  obtain ⟨g,hg⟩ := hf v hv
  apply hg
  rw [mul_comm g, mul_inv_cancel_right,hcv,hca,one_smul]
end H3Rep
end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Pontryagin duality for finite abelian groups

For a finite discrete abelian topological group `A`, the canonical evaluation map

`A → PontryaginDual (PontryaginDual A)`,  `a ↦ (χ ↦ χ a)`

is an isomorphism of topological groups.
-/


open Function Multiplicative

namespace PontryaginDual

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

section LocallyCompact

variable [LocallyCompactSpace A]

/-- The canonical evaluation homomorphism from a locally compact abelian group to its double
Pontryagin dual. -/
def eval : A →ₜ* PontryaginDual (PontryaginDual A) where
  toFun a :=
    { toFun := fun χ ↦ χ a
      map_one' := rfl
      map_mul' := fun χ ψ ↦ rfl
      continuous_toFun := by
        change Continuous (fun χ : A →ₜ* Circle ↦ χ a)
        exact continuous_eval_const a }
  map_one' := PontryaginDual.ext fun χ ↦ OneHomClass.map_one χ
  map_mul' a b := PontryaginDual.ext fun χ ↦ MulHomClass.map_mul χ a b
  continuous_toFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    change Continuous (fun p : A × (A →ₜ* Circle) ↦ p.2 p.1)
    exact continuous_eval.comp continuous_swap

@[simp]
theorem eval_apply (a : A) (χ : PontryaginDual A) : eval a χ = χ a := rfl
end LocallyCompact
end PontryaginDual
end
theorem PontryaginDual.eval_injective_aux (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] :
    Injective (PontryaginDual.eval : G → PontryaginDual (PontryaginDual G)) := by
  refine (injective_iff_map_eq_one (PontryaginDual.eval (A := G))).mpr ?_
  intro a ha
  by_contra h
  obtain ⟨χ,hχ⟩ := H3Rep.char_sep a h
  exact hχ (DFunLike.congr_fun ha χ)
end

/-! ## Realizing one-parameter subgroups -/
section
noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

section Character
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

def wave (b : PontryaginDual G →* Circle) (χ : PontryaginDual G) : C(Bool × G, ℂ) where
  toFun p := ((if p.1 then b χ else 1 : Circle) : ℂ) * (χ p.2 : ℂ)
  continuous_toFun := by
    have h : Continuous (fun i : Bool => ((if i then b χ else 1 : Circle) : ℂ)) :=
      continuous_of_discreteTopology
    exact (h.comp continuous_fst).mul ((continuous_subtype_val.comp χ.continuous).comp continuous_snd)

lemma wave_mul (b : PontryaginDual G →* Circle) (χ ψ : PontryaginDual G) :
    wave b (χ * ψ) = wave b χ * wave b ψ := by
  ext1 p
  rcases p with ⟨i,x⟩
  have he : (χ * ψ) x = χ x * ψ x := rfl
  cases i <;> simp [wave, he, Circle.coe_mul] <;> ring

def waves (b : PontryaginDual G →* Circle) : StarSubalgebra ℂ C(Bool × G, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (wave b))
  star_mem' := by
    change Algebra.adjoin ℂ (range (wave b)) ≤ star (Algebra.adjoin ℂ (range (wave b)))
    refine Algebra.adjoin_le ?_
    rintro - ⟨χ,rfl⟩
    refine Algebra.subset_adjoin ⟨χ⁻¹, ?_⟩
    ext1 ⟨i,x⟩
    have he : (χ⁻¹) x = (χ x)⁻¹ := rfl
    have hc (z : Circle) : (↑z : ℂ)⁻¹ = (starRingEnd ℂ) (↑z) := by
      simpa only [Circle.coe_inv] using Circle.coe_inv_eq_conj z
    cases i <;> simp [wave, he, hc]

lemma waves_span (b : PontryaginDual G →* Circle) :
    (waves b).toSubalgebra.toSubmodule = Submodule.span ℂ (range (wave b)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨1, ?_⟩ ?_ hx
  · ext1 ⟨i,x⟩
    cases i <;> simp [wave]
  · rintro - - - - ⟨χ,rfl⟩ ⟨ψ,rfl⟩
    exact ⟨χ * ψ, wave_mul b χ ψ⟩

lemma waves_sep (b : PontryaginDual G →* Circle)
    (hn : ¬ ∃ x : G, ∀ χ : PontryaginDual G, χ x = b χ) :
    (waves b).SeparatesPoints := by
  intro p q hpq
  suffices ∃ χ, wave b χ p ≠ wave b χ q by
    obtain ⟨χ,hχ⟩ := this
    exact ⟨_, ⟨wave b χ, Algebra.subset_adjoin ⟨χ,rfl⟩, rfl⟩, hχ⟩
  by_contra! he
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  have hh : ∀ χ : PontryaginDual G,
      (if i then b χ else 1) * χ x = (if j then b χ else 1) * χ y := by
    intro χ
    apply Subtype.ext
    simpa only [wave, ContinuousMap.coe_mk, Circle.coe_mul] using he χ
  cases i <;> cases j <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, mul_right_inj] at hh
  · exact hpq (congrArg (Prod.mk false) (PontryaginDual.eval_injective_aux G (PontryaginDual.ext hh)))
  · exact hn ⟨x/y, fun χ => by rw [map_div, div_eq_iff_eq_mul]; exact hh χ⟩
  · exact hn ⟨y/x, fun χ => by rw [map_div, div_eq_iff_eq_mul]; exact (hh χ).symm⟩
  · exact hpq (congrArg (Prod.mk true) (PontryaginDual.eval_injective_aux G (PontryaginDual.ext hh)))


variable [MeasurableSpace G] [BorelSpace G]

def avg (μ : Measure G) [IsFiniteMeasure μ] (i : Bool) : C(Bool × G, ℂ) →L[ℂ] ℂ :=
  let L : C(Bool × G, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f (i,x) ∂μ
      map_add' := by
        intro f g
        exact integral_add
          ((f.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((g.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := by intro c f; exact integral_const_mul c (fun x => f (i,x)) }
  L.mkContinuous (μ.real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => f.norm_coe_le_norm (i,x))

lemma avg_wave (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (b : PontryaginDual G →* Circle) (χ : PontryaginDual G) :
    avg μ true (wave b χ) = avg μ false (wave b χ) := by
  change (∫ x, (b χ : ℂ) * (χ x : ℂ) ∂μ) = ∫ x, (↑(1 : Circle) : ℂ) * (χ x : ℂ) ∂μ
  rw [integral_const_mul, integral_const_mul, Circle.coe_one, one_mul]
  by_cases h : χ = 1
  · rw [h, map_one, Circle.coe_one, one_mul]
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 1 := not_forall.mp (fun h' => h (PontryaginDual.ext h'))
  have hi := integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) a
  simp only [map_mul, Circle.coe_mul, integral_const_mul] at hi
  have hn : (χ a : ℂ) ≠ 1 := fun eq => ha (Subtype.ext eq)
  have hz := (mul_eq_zero.mp (show ((χ a : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0 by
    rw [sub_mul, one_mul, hi, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  rw [hz, mul_zero]

omit [MeasurableSpace G] [BorelSpace G] in
lemma realize (b : PontryaginDual G →* Circle) : ∃ x : G, ∀ χ : PontryaginDual G, χ x = b χ := by
  classical
  by_contra hn
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hh : closure (waves b : Set C(Bool × G, ℂ)) ⊆ {f | avg μ true f = avg μ false f} := by
    apply closure_minimal _ (isClosed_eq (avg μ true).continuous (avg μ false).continuous)
    intro f hf
    change f ∈ (waves b).toSubalgebra.toSubmodule at hf
    rw [waves_span] at hf
    change avg μ true f = avg μ false f
    induction hf using Submodule.span_induction with
    | mem z hz => obtain ⟨χ,rfl⟩ := hz; exact avg_wave μ b χ
    | zero => simp
    | add f g _ _ hf hg => rw [map_add, map_add, hf, hg]
    | smul a f _ hf => rw [map_smul, map_smul, hf]
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (waves_sep b hn)] at hh
  let f : C(Bool × G, ℂ) :=
    ⟨fun p => if p.1 then 1 else 0,
     (continuous_of_discreteTopology (f := fun i : Bool => if i then (1 : ℂ) else 0)).comp continuous_fst⟩
  have h := hh (show f ∈ (⊤ : StarSubalgebra ℂ C(Bool × G, ℂ)) from trivial)
  change (∫ _ : G, (1 : ℂ) ∂μ) = ∫ _ : G, (0 : ℂ) ∂μ at h
  simp [μ] at h
  exact (measureReal_univ_pos (μ := Measure.haar (G := G))).ne' h

end Character

section Arc
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]

lemma infinite_char (χ : PontryaginDual G) (h : χ ≠ 1) : ¬ IsOfFinOrder χ := by
  rintro hf
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  let f : G → ℂ := fun x => χ x
  have hc : Continuous f := continuous_subtype_val.comp χ.continuous
  have hfin : (range f).Finite := by
    refine (Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))).subset ?_
    rintro _ ⟨x,rfl⟩
    have hp : χ x ^ n = 1 := by
      change (PontryaginDual.eval x) χ ^ n = 1
      rw [← map_pow, he, map_one]
    simp [Polynomial.IsRoot.def, f, ← Circle.coe_pow, hp]
  letI : Finite (range f) := hfin.to_subtype
  letI : PreconnectedSpace (range f) := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range hc)
  letI : DiscreteTopology (range f) := inferInstance
  have hs : Subsingleton (range f) := ⟨fun a b => isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b)⟩
  apply h
  apply PontryaginDual.ext
  intro x
  have hx : f x = f 1 := congrArg (fun z : range f => z.val) (hs.elim (rangeFactorization f x) (rangeFactorization f 1))
  exact Subtype.ext (hx.trans (by simp [f]))

lemma arc [Nontrivial G] : ∃ X : ℝ → G, Continuous X ∧ (∀ s t, X (s+t) = X s * X t) ∧ X 1 ≠ 1 := by
  classical
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨χ,hχ⟩ : ∃ χ : PontryaginDual G, χ ≠ 1 := by
    by_contra! hs
    apply hg
    apply PontryaginDual.eval_injective_aux G
    exact PontryaginDual.ext (fun ψ => by rw [hs ψ, map_one, map_one])
  let i : ℤ →+ Additive (PontryaginDual G) := zmultiplesHom _ (Additive.ofMul χ)
  have hi : Injective i := by
    intro a b hab
    apply (injective_zpow_iff_not_isOfFinOrder.mpr (infinite_char χ hχ))
    exact congrArg Additive.toMul hab
  obtain ⟨l,hl⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom i hi
    (zmultiplesHom ℝ Real.pi)
  have hv : l (Additive.ofMul χ) = Real.pi := by
    have := DFunLike.congr_fun hl 1
    simpa [i] using this
  let b (s : ℝ) : PontryaginDual G →* Circle :=
    { toFun := fun ψ => Circle.exp (s * l (Additive.ofMul ψ))
      map_one' := by simp
      map_mul' := by intro ψ φ; simp [mul_add, Circle.exp_add] }
  choose X hX using fun s => realize (b s)
  have hw : ∀ s (ψ : PontryaginDual G), ψ (X s) = Circle.exp (s * l (Additive.ofMul ψ)) := hX
  refine ⟨X, ?_, ?_, ?_⟩
  · let e : G → PontryaginDual G → Circle := fun x ψ => ψ x
    have he : Continuous e := continuous_pi fun ψ => ψ.continuous
    have hi' : Injective e := fun _ _ h => PontryaginDual.eval_injective_aux G (PontryaginDual.ext (congrFun h))
    apply (he.isClosedEmbedding hi').isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro ψ
    change Continuous fun s => ψ (X s)
    simp_rw [hw]
    exact Circle.exp.continuous.comp (continuous_id.mul continuous_const)
  · intro s t
    apply PontryaginDual.eval_injective_aux G
    apply PontryaginDual.ext
    intro ψ
    rw [PontryaginDual.eval_apply, PontryaginDual.eval_apply, map_mul, hw, hw, hw, add_mul, Circle.exp_add]
  · intro h
    have he := hw 1 χ
    rw [h, map_one, hv, one_mul] at he
    exact Circle.exp_pi_ne_one he.symm

end Arc
end H2Proof
end
end

/-! ## Word length estimates -/
section
noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

def heightF (S B : Set G) (n : ℕ) (x : G) : ℝ :=
  ∑ k ∈ Finset.range n, (S ^ k * B).indicator (fun _ => (1 : ℝ)) x

lemma height_bounds (S B : Set G) (n : ℕ) (x : G) :
    0 ≤ heightF S B n x ∧ heightF S B n x ≤ n := by
  unfold heightF
  constructor
  · exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) x
  · apply le_trans (b := ∑ _k ∈ Finset.range n, (1 : ℝ))
    · exact Finset.sum_le_sum fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _
    · simp

lemma height_step {S : Set G} (B : Set G) (n : ℕ) (x : G) {s : G} (hs : s ∈ S) :
    heightF S B n x ≤ 1 + heightF S B n (s*x) := by
  let a (k : ℕ) := (S ^ k * B).indicator (fun _ => (1 : ℝ)) (s*x)
  have h : heightF S B n x ≤ ∑ k ∈ Finset.range n, a (k+1) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hx : x ∈ S ^ k * B
    · have hm : s*x ∈ S ^ (k+1) * B := by
        rw [pow_succ', mul_assoc]
        exact Set.mul_mem_mul hs hx
      simp [a, hx, hm]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : a n ≤ 1 := by simp [a, indicator]; split <;> norm_num
  have h0 : 0 ≤ a 0 := indicator_nonneg (fun _ _ => zero_le_one) _
  change _ ≤ 1 + ∑ k ∈ Finset.range n, a k
  linarith [Finset.sum_range_succ' a n, Finset.sum_range_succ a n]

lemma height_vanish {S V B : Set G} {n : ℕ} (h1 : 1 ∈ S) (hn : S ^ n ⊆ V)
    {x : G} (hx : x ∉ V * B) : heightF S B n x = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact indicator_of_notMem (fun h => hx (Set.mul_subset_mul
    ((pow_subset_pow_right h1 (Finset.mem_range.mp hk).le).trans hn) (Subset.refl B) h)) _

lemma height_diff {S V B : Set G} {n : ℕ} (h1 : 1 ∈ S) (hn : S ^ n ⊆ V)
    {s : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S) (x : G) :
    |heightF S B n (s*x) - heightF S B n x| ≤ 1 ∧
    (x ∉ V * B → heightF S B n (s*x) - heightF S B n x = 0) := by
  constructor
  · have h := height_step B n (s*x) hi
    rw [inv_mul_cancel_left] at h
    exact abs_le.mpr ⟨by linarith [height_step B n x hs], by linarith⟩
  · intro hx
    rw [height_vanish h1 hn hx, sub_zero]
    apply Finset.sum_eq_zero
    intro k hk
    refine indicator_of_notMem (fun h => hx ?_) _
    have hm : s⁻¹ * (s*x) ∈ S ^ (k+1) * B := by
      rw [pow_succ', mul_assoc]
      exact Set.mul_mem_mul hi h
    rw [inv_mul_cancel_left] at hm
    exact Set.mul_subset_mul ((pow_subset_pow_right h1 (Finset.mem_range.mp hk)).trans hn)
      (Subset.refl B) hm

lemma tube_one {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : G → X → Prop} (ho : IsOpen {p : G × X | P p.1 p.2}) (h : ∀ x ∈ K, P 1 x) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ K, P g x := by
  obtain ⟨u,v,hu,_,hu1,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : G))) hK ho (by
      rintro ⟨g,x⟩ ⟨hg,hx⟩
      change g = 1 at hg
      subst g
      exact h x hx)
  filter_upwards [hu.mem_nhds (hu1 (mem_singleton 1))] with g hg
  exact fun x hx => hsub (mk_mem_prod hg (hv hx))

lemma stable_step (F : G → ℝ) (hF : ∀ x, 0 ≤ F x) {s g : G} {δ : ℝ}
    (h : ∀ i : ℕ, F (s^(i+1)*g) - F (s^i*g) ≤ F (s*g) - F g + δ) :
    F g - δ ≤ F (s*g) := by
  by_contra! hf
  let r := F g - δ - F (s*g)
  obtain ⟨n,hn⟩ := exists_nat_gt (F g / r)
  have hb : ∀ i : ℕ, F (s^i*g) ≤ F g - i*r := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => push_cast; unfold r at *; linarith [h i]
  have hl := (div_lt_iff₀ (show 0 < r by unfold r; linarith)).mp hn
  linarith [hF (s^n*g), hb n]

section Smoothing
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {S V B : Set G} {n : ℕ} {f : G → ℝ}

def smooth (μ : Measure G) (S B : Set G) (n : ℕ) (f : G → ℝ) (g : G) :=
  ∫ x, heightF S B n x * f (g⁻¹*x) ∂μ

lemma height_int (hB : IsOpen B) (hf : Continuous f) (hc : HasCompactSupport f)
    (s g : G) : Integrable (fun x => heightF S B n (s*x) * f (g⁻¹*x)) μ := by
  have hh : Measurable (heightF S B n) := by
    unfold heightF
    exact Finset.measurable_fun_sum _ (fun k _ =>
      measurable_const.indicator (hB.mul_left.measurableSet))
  have hg : Integrable (fun x => f (g⁻¹*x)) μ :=
    (hf.comp (Homeomorph.mulLeft g⁻¹).continuous).integrable_of_hasCompactSupport
      (hc.comp_homeomorph _)
  apply hg.bdd_mul (c := (n : ℝ)) (hh.comp (Homeomorph.mulLeft s).continuous.measurable).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖heightF S B n (s*x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (height_bounds _ _ _ _).1]
    exact (height_bounds _ _ _ _).2

lemma smooth_sub (hB : IsOpen B) (hf : Continuous f) (hc : HasCompactSupport f)
    (s g : G) :
    smooth μ S B n f (s*g) - smooth μ S B n f g =
    ∫ x, (heightF S B n (s*x) - heightF S B n x) * f (g⁻¹*x) ∂μ := by
  unfold smooth
  rw [← integral_mul_left_eq_self (μ := μ) (fun x => heightF S B n x * f ((s*g)⁻¹*x)) s]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, sub_mul]
  exact (integral_sub (height_int hB hf hc s g) (by
    simpa using height_int (μ := μ) (S := S) (n := n) hB hf hc 1 g)).symm

lemma smooth_step (hB : IsOpen B) (hf : Continuous f) (hc : HasCompactSupport f)
    (hf0 : 0 ≤ f) (h1 : 1 ∈ S) (hn : S^n ⊆ V) (K : Set G)
    (hK : IsCompact K) (hsub : V * B ⊆ K) {s g : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S)
    {ε : ℝ} (he : ∀ i : ℕ, ∀ x ∈ K, |f ((s^i*g)⁻¹*x) - f (g⁻¹*x)| ≤ ε) :
    smooth μ S B n f g - ε * μ.real K ≤ smooth μ S B n f (s*g) := by
  apply stable_step
  · intro y
    exact integral_nonneg fun x => mul_nonneg (height_bounds _ _ _ _).1 (hf0 _)
  intro i
  rw [pow_succ', mul_assoc, smooth_sub hB hf hc, smooth_sub hB hf hc]
  let d (x : G) := heightF S B n (s*x) - heightF S B n x
  have hd (a : G) : Integrable (fun x => d x * f (a⁻¹*x)) μ := by
    simp only [d, sub_mul]
    exact (height_int hB hf hc s a).sub (by
      simpa using height_int (μ := μ) (S := S) (n := n) hB hf hc 1 a)
  apply sub_le_iff_le_add'.mp
  rw [← integral_sub (hd (s^i*g)) (hd g)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (by
    intro x hx
    have hz : d x = 0 := (height_diff h1 hn hs hi x).2 (fun h => hx (hsub h))
    simp only [hz, zero_mul, sub_self])]
  refine le_trans (Real.le_norm_self _) (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_)
  intro x hx
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (height_diff h1 hn hs hi x).1).trans (he i x hx)
end Smoothing

variable [LocallyCompactSpace G]
lemma doubling {V O : Set G} (hV : IsCompact V) (hO : IsOpen O) (hVO : V ⊆ O) :
    ∃ W ∈ 𝓝 (1 : G), ∀ (S : Set G), 1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ s ∈ S, ∀ i : ℕ, s^i ∈ W) → ∀ n : ℕ, S^n ⊆ V → S^(n+n) ⊆ O := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have ht : ∀ᶠ z in 𝓝 (1 : G), ∀ x ∈ V, x*z ∈ O :=
    tube_one hV (P := fun z x => x*z ∈ O) (hO.preimage (continuous_snd.mul continuous_fst))
      (by simpa using (show ∀ x ∈ V, x ∈ O from fun x hx => hVO hx))
  have hm : ∀ᶠ p : G × G in 𝓝 (1,1), ∀ x ∈ V, x*(p.1*p.2⁻¹) ∈ O := by
    have hh : Tendsto (fun p : G × G => p.1 * p.2⁻¹) (𝓝 (1,1)) (𝓝 1) := by
      have h : Continuous (fun p : G × G => p.1 * p.2⁻¹) := by fun_prop
      simpa only [inv_one, mul_one] using h.continuousAt (x := (1,1)) |>.tendsto
    exact hh.eventually ht
  rw [nhds_prod_eq] at hm
  obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hm
  obtain ⟨B,hB,hB1,hBV,hBc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hu hv)))
  have hBo : ∀ x ∈ V, ∀ a ∈ B, ∀ b ∈ B, x * (a*b⁻¹) ∈ O := by
    have hsub : B ⊆ u ∩ v := subset_closure.trans (hBV.trans interior_subset)
    exact fun x hx a ha b hb => huv (mk_mem_prod (hsub ha).1 (hsub hb).2) x hx
  obtain ⟨f,hf1,hfz,hfc,hfr⟩ := exists_continuous_one_zero_of_isCompact
    isCompact_singleton hB.isClosed_compl (disjoint_compl_right.mono_left hB1)
  have hf0 : 0 ≤ (f : G → ℝ) := fun x => (hfr x).1
  let c := ∫ x, f x ∂μ
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero f.continuous
    (f.continuous.integrable_of_hasCompactSupport hfc) hf0
    (x := 1) (by rw [hf1 (mem_singleton 1)]; exact one_ne_zero)
  let K := V * closure B
  have hK : IsCompact K := hV.mul hBc
  let ε := c / (4 * (μ.real K + 1))
  have hp : 0 < ε := by unfold ε; positivity
  have he : 2 * (ε * μ.real K) < c := by
    have eq : ε * (4 * (μ.real K + 1)) = c := div_mul_cancel₀ _ (by positivity)
    linarith
  let P (s : G) (p : G × G) := |f ((s*p.1)⁻¹*p.2) - f (p.1⁻¹*p.2)| < ε
  have hP : ∀ᶠ s in 𝓝 (1 : G), ∀ p ∈ (V*V) ×ˢ K, P s p :=
    tube_one ((hV.mul hV).prod hK) (P := P)
      (isOpen_lt (by fun_prop) continuous_const) (by intro x _; simpa [P] using hp)
  refine ⟨_,hP,?_⟩
  intro S h1 hi hw n hn
  by_cases hz : n = 0
  · simpa [hz] using hn.trans hVO
  let F := smooth μ S B n f
  have hF : F 1 = n*c := by
    unfold F smooth c
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inv_one, one_mul]
    by_cases hx : x ∈ B
    · have hh (k : ℕ) : x ∈ S^k * B := by
        simpa using Set.mul_mem_mul (Set.one_mem_pow h1 (n := k)) hx
      simp [heightF, hh]
    · have : f x = 0 := hfz hx
      rw [this, mul_zero, mul_zero]
  have hstep : ∀ g ∈ V*V, ∀ s ∈ S, F g - ε * μ.real K ≤ F (s*g) := by
    intro g hg s hs
    apply smooth_step hB f.continuous hfc hf0 h1 hn K hK
      (Set.mul_subset_mul (Subset.refl _) subset_closure) hs (hi s hs)
    exact fun i x hx => (hw s hs i (g,x) (mk_mem_prod hg hx)).le
  have hl : ∀ k : ℕ, k ≤ n+n → ∀ g ∈ S^k, n*c - k*(ε * μ.real K) ≤ F g := by
    intro k
    induction k with
    | zero => intro _ g hg; simp at hg; simp [hg,hF]
    | succ k ih =>
      intro hk g hg
      rw [pow_succ'] at hg
      obtain ⟨s,hs,y,hy,rfl⟩ := hg
      have hy' := pow_subset_pow_right h1 (show k ≤ n+n by omega) hy
      rw [pow_add] at hy'
      have hh := hstep y (Set.mul_subset_mul hn hn hy') s hs
      push_cast
      linarith [ih (by omega) y hy]
  intro g hg
  have hpos : 0 < F g := by
    have hh := hl (n+n) le_rfl g hg
    push_cast at hh
    nlinarith [mul_lt_mul_of_pos_left he (show (0 : ℝ) < n by positivity)]
  by_contra hgo
  have hzero : F g = 0 := by
    unfold F smooth
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ V * B
    · obtain ⟨y,hy,a,ha,rfl⟩ := hx
      have hnb : g⁻¹ * (y*a) ∉ B := by
        intro hb
        apply hgo
        convert hBo y hy a ha _ hb using 1
        group
      have h : f (g⁻¹ * (y*a)) = 0 := hfz hnb
      simp [h]
    · simp [height_vanish h1 hn hx]
  exact hpos.ne' hzero

end H2Proof
end
end

/-! ## Detecting escape -/
section
noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

open InnerProductSpace
open scoped RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma escape_norm {A : Type} [NormedRing A] [NormedSpace ℝ A] (x : A) (hx : ‖x-1‖ ≤ 1/2) (hn : 0 < ‖x-1‖) :
    ‖x-1‖ < ‖x*x-1‖ := by
  have h := norm_sub_le (x*x-1) ((x-1)*(x-1))
  rw [show x*x-1-(x-1)*(x-1) = (2:ℕ) • (x-1) by noncomm_ring, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  push_cast at h
  nlinarith [norm_mul_le (x-1) (x-1)]

lemma detector_aux {A : Type} [NormedRing A] [NormedSpace ℝ A] (L : G → A)
    (hc : Continuous L) (h1 : L 1 = 1) (hm : ∀ b, L (b*b) = L b * L b) (g : G) (hg : L g ≠ 1) :
    ∃ f : G → ℝ, Continuous f ∧ f 1 = 0 ∧ (∃ a, 0 < f a) ∧
    ∀ x, f x ≤ 1/2 → 0 < f x → f x < f (x*x) := by
  refine ⟨fun b => ‖L b - 1‖, (hc.sub continuous_const).norm, by simp [h1],
    ⟨g,norm_pos_iff.mpr (sub_ne_zero.mpr hg)⟩, ?_⟩
  intro b hb hp
  dsimp only
  rw [hm]
  exact escape_norm _ hb hp

lemma detector [Nontrivial G] : ∃ f : G → ℝ, Continuous f ∧ f 1 = 0 ∧ (∃ a, 0 < f a) ∧
    ∀ x, f x ≤ 1/2 → 0 < f x → f x < f (x*x) := by
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  obtain ⟨V,i,j,k,l,F,hc,_,hf⟩ := H3Rep.rep a ha
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨g,hg⟩ := hf x hx
  apply detector_aux F hc (map_one F) (fun b => map_mul F b b) (g*a*g⁻¹)
  intro h
  exact hg (by rw [h]; rfl)
end H2Proof
end
end

/-! ## Trapping -/
section
noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

open scoped Pointwise
variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] {p : Ultrafilter I} {S : I → Set G}

def limits (p : Ultrafilter I) (A : I → Set G) : Set G :=
  {x | ∃ a : I → G, (∀ᶠ i in (p : Filter I), a i ∈ A i) ∧ Tendsto a p (𝓝 x)}

lemma limits_upper {A : I → Set G} {V O : Set G} (hV : IsCompact V)
    (hA : ∀ᶠ i in (p : Filter I), A i ⊆ V)
    (hO : IsOpen O) (hs : limits p A ⊆ O) : ∀ᶠ i in (p : Filter I), A i ⊆ O := by
  classical
  by_contra hn
  have he : ∀ᶠ i in (p : Filter I), ∃ x ∈ A i, x ∉ O :=
    (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)).mono
      fun _ h => not_subset.mp h
  let a (i : I) := if h : ∃ x ∈ A i, x ∉ O then h.choose else 1
  have ha : ∀ᶠ i in (p : Filter I), a i ∈ A i ∧ a i ∉ O := by
    filter_upwards [he] with i hi
    simpa only [a, dif_pos hi] using hi.choose_spec
  obtain ⟨x,hx,h⟩ := hV.ultrafilter_le_nhds (p.map a) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hA,ha] with i hi hi'
    exact hi hi'.1)
  rw [Ultrafilter.coe_map] at h
  have ht : Tendsto a p (𝓝 x) := h
  have hxO := hs (show x ∈ limits p A from ⟨a, ha.mono fun _ b => b.1, ht⟩)
  obtain ⟨i,hi,hi'⟩ := (ha.and (ht.eventually (hO.eventually_mem hxO))).exists
  exact hi.2 hi'

lemma inv_stable {A : Set G} (hi : ∀ x ∈ A, x⁻¹ ∈ A) (n : ℕ) :
    ∀ x ∈ A^n, x⁻¹ ∈ A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    rw [mul_inv_rev, pow_succ']
    exact Set.mul_mem_mul (hi b hb) (ih a ha)

structure Tiny (p : Ultrafilter I) (S : I → Set G) : Prop where
  one : ∀ i, 1 ∈ S i
  inv : ∀ i, ∀ s ∈ S i, s⁻¹ ∈ S i
  small : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ i in (p : Filter I), ∀ s ∈ S i, ∀ j : ℕ, s^j ∈ W

lemma limit_group (h : Tiny p S) {n : I → ℕ} {V : Set G} (hV : IsCompact V)
    (hb : ∀ᶠ i in (p : Filter I), S i ^ n i ⊆ V) :
    ∃ K : Subgroup G, (K : Set G) = closure (limits p (fun i => S i ^ n i)) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ V := by
  let A := fun i => S i ^ n i
  let L := limits p A
  have hs : closure L ⊆ V := by
    apply closure_minimal _ hV.isClosed
    rintro x ⟨a,ha,ht⟩
    exact hV.isClosed.mem_of_tendsto ht ((hb.and ha).mono fun _ b => b.1 b.2)
  have hk := hV.of_isClosed_subset isClosed_closure hs
  have hm : ∀ x ∈ L, ∀ y ∈ L, x*y ∈ closure L := by
    rintro x ⟨a,ha,hx⟩ y ⟨b,hb',hy⟩
    by_contra hn
    obtain ⟨O,ho,hlo,hOc,_⟩ := exists_open_between_and_isCompact_closure hk
      (isClosed_singleton (x := x*y)).isOpen_compl (by simpa using hn)
    obtain ⟨U,hu,hlu,hU,hcu⟩ := exists_open_between_and_isCompact_closure hk ho hlo
    obtain ⟨W,hw,hW⟩ := doubling hcu ho hU
    have hev := limits_upper hV hb hu (subset_closure.trans hlu)
    have hxy : x*y ∈ closure O := by
      apply isClosed_closure.mem_of_tendsto (hx.mul hy)
      filter_upwards [hev,h.small W hw,ha,hb'] with i hi hi' hai hbi
      apply subset_closure
      apply hW (S i) (h.one i) (h.inv i) hi' (n i) (hi.trans subset_closure)
      rw [pow_add]
      exact Set.mul_mem_mul hai hbi
    exact hOc hxy rfl
  have hone : (1 : G) ∈ L :=
    ⟨fun _ => 1, Eventually.of_forall (fun i => one_mem_pow (h.one i)), tendsto_const_nhds⟩
  have hinv : ∀ x ∈ L, x⁻¹ ∈ L := by
    rintro x ⟨a,ha,ht⟩
    exact ⟨fun i => (a i)⁻¹, ha.mono (fun i hi => inv_stable (h.inv i) (n i) _ hi), ht.inv⟩
  let K : Subgroup G :=
    { carrier := closure L
      one_mem' := subset_closure hone
      mul_mem' := fun {x y} hx hy => by
        simpa only [closure_closure] using map_mem_closure₂ (f := (· * ·)) continuous_mul hx hy hm
      inv_mem' := fun {x} hx => map_mem_closure continuous_inv hx (fun a b => hinv a b) }
  exact ⟨K,rfl,hk,hs⟩


lemma crossing (h : Tiny p S) {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U)
    (hc : IsCompact (closure U)) (he : ∀ i, ∃ k : ℕ, ¬ S i ^ k ⊆ U) :
    ∃ (n : I → ℕ) (K : Subgroup G), (K : Set G) = closure (limits p (fun i => S i ^ n i)) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ closure U ∧ ¬ (K : Set G) ⊆ U ∧
      ∀ i, ¬ S i ^ (n i + 1) ⊆ U ∧ ∀ k : ℕ, (¬ S i ^ k ⊆ U) → n i < k := by
  classical
  let n (i : I) := Nat.find (he i) - 1
  have hz (i : I) : Nat.find (he i) ≠ 0 := by
    intro hi
    have hn := Nat.find_spec (he i)
    rw [hi] at hn
    exact hn (by simpa using h1)
  have hn (i : I) : ¬ S i ^ (n i + 1) ⊆ U ∧ ∀ k : ℕ, (¬ S i ^ k ⊆ U) → n i < k := by
    constructor
    · rw [show n i + 1 = Nat.find (he i) by unfold n; have := hz i; omega]
      exact Nat.find_spec (he i)
    · intro k hk
      have := Nat.find_min' (he i) hk
      have := hz i
      unfold n
      omega
  have hb : ∀ᶠ i in (p : Filter I), S i ^ n i ⊆ closure U := by
    refine Eventually.of_forall fun i => Subset.trans ?_ subset_closure
    by_contra hi
    exact lt_irrefl _ ((hn i).2 _ hi)
  obtain ⟨K,hK,hcK,hKU⟩ := limit_group h hc hb
  refine ⟨n,K,hK,hcK,hKU,?_,hn⟩
  intro hsub
  obtain ⟨B,hB,hKB,hBU,hBC⟩ := exists_open_between_and_isCompact_closure hcK hU hsub
  have hl : limits p (fun i => S i ^ n i) ⊆ B := subset_closure.trans (hK ▸ hKB)
  obtain ⟨W,hw,hW⟩ := doubling hBC hU hBU
  obtain ⟨i,hi,hW',hu⟩ := ((limits_upper hc hb hB hl).and
    ((h.small W hw).and (h.small U (hU.mem_nhds h1)))).exists
  apply (hn i).1
  by_cases hi0 : n i = 0
  · rw [hi0, zero_add, pow_one]
    exact fun s hs => by simpa using hu s hs 1
  exact (pow_subset_pow_right (h.one i) (show n i + 1 ≤ n i + n i by omega)).trans
    (hW _ (h.one i) (h.inv i) hW' (n i) (hi.trans subset_closure))

lemma impossible (h : Tiny p S) {O : Set G} (ho : IsOpen O) (ho1 : 1 ∈ O)
    (he : ∀ i, ∃ k : ℕ, ¬ S i ^ k ⊆ O) : False := by
  obtain ⟨U,hU,h1,hUO,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) ho (singleton_subset_iff.mpr ho1)
  obtain ⟨n,K,hK,hcK,hKU,hnK,hn⟩ := crossing h hU (h1 (mem_singleton 1)) hc
    (fun i => by obtain ⟨k,hk⟩ := he i; exact ⟨k,fun hh => hk (hh.trans (subset_closure.trans hUO))⟩)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcK
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hnK
  haveI : Nontrivial K := ⟨⟨⟨x,hx⟩,1,fun heq => hxu (by
    have : x = 1 := congrArg Subtype.val heq
    exact h1 this)⟩⟩
  obtain ⟨f,hf,hf1,⟨a,ha⟩,hg⟩ := detector (G := K)
  let D := Subtype.val '' {b : K | f b ≤ 0}
  let Z := Subtype.val '' {b : K | min (f a) (1/2) ≤ f b}
  have hD : IsCompact D := (isClosed_le hf continuous_const).isCompact.image continuous_subtype_val
  have hZ : IsCompact Z := (isClosed_le continuous_const hf).isCompact.image continuous_subtype_val
  have hDZ : D ⊆ Zᶜ := by
    rintro _ ⟨b,hb,rfl⟩ ⟨c,hc',heq⟩
    have : c = b := Subtype.ext heq
    subst c
    change f b ≤ 0 at hb
    change min (f a) (1/2) ≤ f b at hc'
    exact (lt_min ha (by norm_num : (0:ℝ) < 1/2)).not_ge (hc'.trans hb)
  obtain ⟨B,hB,hDB,hBZ,hBC⟩ := exists_open_between_and_isCompact_closure hD hZ.isClosed.isOpen_compl hDZ
  let W := B ∩ O
  have hw : IsOpen W := hB.inter ho
  have hw1 : (1 : G) ∈ W := ⟨hDB ⟨1,hf1.le,rfl⟩, ho1⟩
  have hwc : IsCompact (closure W) := hBC.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  obtain ⟨m,J,hJ,hcJ,hJW,hnJ,hm⟩ := crossing h hw hw1 hwc (fun i => by obtain ⟨k,hk⟩ := he i; exact ⟨k,fun hh => hk (hh.trans inter_subset_right)⟩)
  have hmn : ∀ᶠ i in (p : Filter I), m i ≤ n i := by
    by_contra hh
    have hl := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
    have hh' : (K : Set G) ⊆ closure B := by
      rw [hK]
      apply closure_minimal _ isClosed_closure
      rintro y ⟨t,ht,ht'⟩
      apply isClosed_closure.mem_of_tendsto ht'
      filter_upwards [hl,ht] with i hi hi'
      have hsi : S i ^ n i ⊆ W := by
        by_contra he'
        exact hi ((hm i).2 _ he').le
      exact subset_closure (hsi hi').1
    exact hBZ (hh' a.2) ⟨a,min_le_left (f a) (1/2),rfl⟩
  have hsub : (J : Set G) ⊆ K := by
    rw [hJ,hK]
    apply closure_mono
    rintro y ⟨b,hb,ht⟩
    refine ⟨b,?_,ht⟩
    filter_upwards [hb,hmn] with i hi hle
    exact pow_subset_pow_right (h.one i) hle hi
  have hJC : IsCompact {b : K | (b : G) ∈ J} :=
    (hcJ.isClosed.preimage (continuous_subtype_val (p := fun x => x ∈ K))).isCompact
  obtain ⟨b,hb,hmax⟩ := hJC.exists_isMaxOn ⟨1,J.one_mem⟩ hf.continuousOn
  have hb' : f b < 1/2 := lt_of_not_ge fun hge =>
    hBZ (closure_mono inter_subset_left (hJW hb)) ⟨b,(min_le_right _ _).trans hge,rfl⟩
  have hb0 : f b ≤ 0 := le_of_not_gt fun hp =>
    (hg b hb'.le hp).not_ge (hmax (show b*b ∈ {z : K | (z : G) ∈ J} from J.mul_mem hb hb))
  apply hnJ
  intro y hy
  have hdy : y ∈ D := ⟨⟨y,hsub hy⟩, (hmax (show (⟨y,hsub hy⟩ : K) ∈ {z : K | (z : G) ∈ J} from hy)).trans hb0, rfl⟩
  exact ⟨hDB hdy, hUO (hKU (hsub hy))⟩

lemma trapping {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    ∃ (K : Subgroup G) (W : Set G), IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧
      W ∈ 𝓝 (1 : G) ∧ ∀ J : Subgroup G, (J : Set G) ⊆ W → J ≤ K := by
  classical
  obtain ⟨O,ho,ho1,hOV,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hv))
  let D := {u : Set G // u ∈ 𝓝 (1 : G)}
  let F := comap (fun i : D => i.val) (𝓝 (1 : G)).smallSets
  haveI : F.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨u,hu,hut⟩ := eventually_smallSets.mp (show ∀ᶠ i in (𝓝 (1 : G)).smallSets, i ∈ t from ht)
    exact ⟨⟨u,hu⟩,hut u (Subset.refl _)⟩
  let q := Ultrafilter.of F
  let A (i : D) := {x : G | ∃ H : Subgroup G, (H : Set G) ⊆ i.val ∧ x ∈ H}
  have h : Tiny q A := by
    constructor
    · intro i
      exact ⟨⊥, by simpa using mem_of_mem_nhds i.property, Subgroup.one_mem _⟩
    · rintro i x ⟨H,hH,hx⟩
      exact ⟨H,hH,H.inv_mem hx⟩
    · intro W hw
      have ht : Tendsto (fun i : D => i.val) q (𝓝 (1 : G)).smallSets :=
        tendsto_comap.mono_left (Ultrafilter.of_le F)
      filter_upwards [ht.eventually (eventually_smallSets_subset.mpr hw)] with i hi
      rintro s ⟨H,hH,hs⟩ j
      exact hi (hH (H.pow_mem hs j))
  obtain ⟨i,hi⟩ : ∃ i, ∀ k : ℕ, A i ^ k ⊆ O := by
    by_contra! he
    exact impossible h ho (ho1 rfl) he
  let H : Subgroup G :=
    { carrier := {x | ∃ k : ℕ, x ∈ A i ^ k}
      one_mem' := ⟨1,one_mem_pow (h.one i)⟩
      inv_mem' := by rintro x ⟨k,hx⟩; exact ⟨k,inv_stable (h.inv i) k x hx⟩
      mul_mem' := by
        rintro x y ⟨k,hx⟩ ⟨l,hy⟩
        exact ⟨k+l,by rw [pow_add]; exact Set.mul_mem_mul hx hy⟩ }
  have hsub : (H.topologicalClosure : Set G) ⊆ closure O := by
    apply closure_mono
    rintro x ⟨k,hx⟩
    exact hi k hx
  refine ⟨H.topologicalClosure,i.val,hc.of_isClosed_subset H.isClosed_topologicalClosure hsub,
    hsub.trans (hOV.trans interior_subset),i.property,?_⟩
  intro J hj x hx
  apply H.le_topologicalClosure
  exact ⟨1,by rw [pow_one]; exact ⟨J,hj,hx⟩⟩

end H2Proof
end
end

/-! ## Dimension bound and the connected abelian case -/
section
noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma transversal {X : ℝ → G} (hc : Continuous X) (hm : ∀ s t, X (s+t) = X s * X t)
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) (h : X 1 ∉ J) :
    ∃ t : ℝ → ℝ, Continuous t ∧ ∀ a b, (X (t b))⁻¹ * X (t a) ∈ J → a = b := by
  have hz : X 0 = 1 := by
    have hp := hm 0 0
    rw [add_zero] at hp
    exact mul_left_cancel (hp.symm.trans (mul_one (X 0)).symm)
  have hn (s : ℝ) : X (-s) = (X s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hm, neg_add_cancel, hz]
  let M : AddSubgroup ℝ :=
    { carrier := X ⁻¹' (J : Set G)
      zero_mem' := by show X 0 ∈ J; rw [hz]; exact J.one_mem
      add_mem' := fun {s t} hs ht => by show X (s+t) ∈ J; rw [hm]; exact J.mul_mem hs ht
      neg_mem' := fun {s} hs => by show X (-s) ∈ J; rw [hn]; exact J.inv_mem hs }
  have hd : IsDiscrete (M : Set ℝ) := by
    rcases M.dense_or_isCyclic with hh | hcyc
    · exact False.elim (h (closure_minimal (Subset.refl _) (hJ.preimage hc) (hh 1)))
    · obtain ⟨a, ha⟩ := hcyc
      have hM : M = AddSubgroup.zmultiples (a : ℝ) := by
        ext x
        constructor
        · intro hx
          obtain ⟨z, hz⟩ := ha ⟨x, hx⟩
          exact ⟨z, congrArg (fun y : M => (y : ℝ)) hz⟩
        · rintro ⟨z, rfl⟩
          exact M.zsmul_mem a.property z
      rw [hM, isDiscrete_iff_discreteTopology]
      exact inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (a : ℝ)))
  obtain ⟨U,hu,hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 0 M.zero_mem
  have h0 : (0 : ℝ) ∈ U := (show (0 : ℝ) ∈ U ∩ M by rw [hU]; rfl).1
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h0)
  let e := orderIsoIooNegOneOne ℝ
  let t := fun a => r / 2 * (e a : ℝ)
  refine ⟨t,continuous_const.mul (continuous_subtype_val.comp e.continuous),?_⟩
  intro a b hab
  have hmem : -t b + t a ∈ M := by
    change X _ ∈ J
    rw [hm,hn]
    exact hab
  have hb (x : ℝ) : -(r/2) < t x ∧ t x < r/2 := by
    obtain ⟨hl,hu'⟩ := (e x).property
    unfold t
    constructor <;> nlinarith
  have hm' : -t b + t a ∈ U ∩ M := by
    refine ⟨hball ?_, hmem⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hb a,hb b]
  rw [hU,mem_singleton_iff] at hm'
  have ht : t a = t b := by linarith
  exact e.injective (Subtype.ext (mul_left_cancel₀ (by positivity : r/2 ≠ 0) ht))

variable [LocallyCompactSpace G]

lemma cubes (h : ∀ U ∈ 𝓝 (1 : G), ∃ X : ℝ → G, Continuous X ∧
    (∀ s t, X (s+t) = X s * X t) ∧ X 1 ≠ 1 ∧ ∀ s, X s ∈ U) (n : ℕ) :
    ∀ V ∈ 𝓝 (1 : G), ∃ (K : Subgroup G) (Y : (Fin n → ℝ) → G),
    IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧ Continuous Y ∧ Injective Y ∧ ∀ a, Y a ∈ K := by
  induction n with
  | zero =>
    intro V hv
    exact ⟨⊥,fun _ => 1,by simpa using (isCompact_singleton (x := (1 : G))),
      by simpa using mem_of_mem_nhds hv, continuous_const,fun a b _ => Subsingleton.elim a b,
      fun _ => Subgroup.one_mem _⟩
  | succ n ih =>
    intro V hv
    obtain ⟨K,W,hK,hKV,hw,htrap⟩ := trapping hv
    obtain ⟨X,hc,hm,hne,hX⟩ := h W hw
    have hXK (s : ℝ) : X s ∈ K := by
      have hz : X 0 = 1 := by
        have hp := hm 0 0
        rw [add_zero] at hp
        exact mul_left_cancel (hp.symm.trans (mul_one (X 0)).symm)
      let H : Subgroup G :=
        { carrier := range X
          one_mem' := ⟨0,hz⟩
          mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,hm a b⟩
          inv_mem' := by
            rintro _ ⟨a,rfl⟩
            exact ⟨-a,eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel,hz])⟩ }
      exact htrap H (range_subset_iff.mpr hX) (mem_range_self s)
    obtain ⟨J,Y,hJ,hJW,hy,hi,hyj⟩ := ih (W ∩ {X 1}ᶜ)
      (inter_mem hw (compl_singleton_mem_nhds hne.symm))
    obtain ⟨t,ht,hsep⟩ := transversal hc hm J hJ.isClosed (fun hj => (hJW hj).2 rfl)
    let tail := fun a : Fin (n+1) → ℝ => fun i : Fin n => a i.succ
    refine ⟨K,fun a => X (t (a 0)) * Y (tail a),hK,hKV,?_,?_,?_⟩
    · exact (hc.comp (ht.comp (continuous_apply _))).mul
        (hy.comp (continuous_pi fun i => continuous_apply i.succ))
    · intro a b he
      dsimp only at he
      have h0 : a 0 = b 0 := by
        apply hsep
        have he' : (X (t (b 0)))⁻¹ * X (t (a 0)) = Y (tail b) * (Y (tail a))⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
        rw [he']
        exact J.mul_mem (hyj _) (J.inv_mem (hyj _))
      rw [h0] at he
      have htail := hi (mul_left_cancel he)
      exact funext (Fin.cases h0 (fun i => congrFun htail i))
    · exact fun a => K.mul_mem (hXK _) (htrap J (hJW.trans inter_subset_left) (hyj _))


open OMAH5Dim
lemma dim_bound {k m : ℕ} (hmk : m < k) (f : (Fin k → ℝ) → EuclideanSpace ℝ (Fin m))
    (hc : Continuous f) (hi : Injective f) : False := by
  let πL : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    padL m k ∘ₗ truncL hmk.le
  have hdet : πL.det = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    refine ⟨EuclideanSpace.single (⟨k - 1, by omega⟩ : Fin k) (1 : ℝ), ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      have : truncL hmk.le (EuclideanSpace.single (⟨k - 1, by omega⟩ : Fin k) (1 : ℝ)) = 0 := by
        ext j
        simp only [truncL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply]
        rw [if_neg]
        · rfl
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega
      simp [πL, this]
    · intro h
      have := congrArg (fun v => v (⟨k - 1, by omega⟩ : Fin k)) h
      simp at this

  let e := EuclideanSpace.equiv (Fin k) ℝ
  refine no_inj_into_singular (n := k) (fun x => padL m k (f (e x))) ?_ ?_
    (LinearMap.toContinuousLinearMap πL) (by simpa using hdet) ?_
  · exact ((LinearMap.continuous_of_finiteDimensional (padL m k)).comp
      (hc.comp e.continuous)).continuousOn
  · intro x hx y hy he
    have h1 := congrArg (truncL hmk.le) he
    simp only [trunc_pad] at h1
    exact e.injective (hi h1)
  · intro x _
    simp [πL, trunc_pad]

end H2Proof
end

open Set Topology

theorem h2checked : ∀ (n : ℕ) (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H],
  ∃ U : Set H, U ∈ 𝓝 (1 : H) ∧ ∀ C : Subgroup H,
    IsCompact (C : Set H) → IsConnected (C : Set H) →
    (∀ x ∈ C, ∀ y ∈ C, x*y=y*x) → (C : Set H) ⊆ U → C = ⊥ := by
  intro n H _ _ _ _ _ _
  letI : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  by_contra! bad
  have h : ∀ U ∈ 𝓝 (1 : H), ∃ X : ℝ → H, Continuous X ∧
      (∀ s t, X (s+t) = X s * X t) ∧ X 1 ≠ 1 ∧ ∀ s, X s ∈ U := by
    intro U hu
    obtain ⟨C,hc,hd,hm,hsub,hne⟩ := bad U hu
    letI : CommGroup C := { (inferInstance : Group C) with
      mul_comm := fun x y => Subtype.ext (hm x x.2 y y.2) }
    haveI : CompactSpace C := isCompact_iff_compactSpace.mp hc
    haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hd
    haveI : Nontrivial C := C.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨X,hX,hadd,hX1⟩ := H2Proof.arc (G := C)
    exact ⟨fun s => (X s : H),continuous_subtype_val.comp hX,
      fun s t => congrArg Subtype.val (hadd s t),
      fun he => hX1 (Subtype.ext he),fun s => hsub (X s).2⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : H)
  obtain ⟨K,Y,_,hK,hY,hi,hyk⟩ := H2Proof.cubes h (n+1) e.source
    (e.open_source.mem_nhds (mem_chart_source _ _))
  exact H2Proof.dim_bound (Nat.lt_succ_self n) (fun a => e (Y a))
    (e.continuousOn.comp_continuous hY (fun a => hK (hyk a)))
    (fun a b he => hi (e.injOn (hK (hyk a)) (hK (hyk b)) he))
end

/-! ## Isolating kernels -/
section
noncomputable section
namespace H3Proof
open Function Set Filter Topology MeasureTheory

open InnerProductSpace
open scoped RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Isolates (G : Type) [Group G] [TopologicalSpace G] (K : Subgroup G) :=
  IsClosed (K : Set G) ∧ ∃ U : Set G, IsOpen U ∧ (K : Set G) ⊆ U ∧
    ∀ J : Subgroup G, (J : Set G) ⊆ U → J ≤ K

lemma sep_ring {A : Type} [NormedRing A] [NormedSpace ℝ A] (F : G → A)
    (hcF : Continuous F) (hF1 : F 1 = 1) (hFm : ∀ b c, F (b*c) = F b * F c)
    (a : G) (hn : F a ≠ 1) : ∃ K : Subgroup G, Isolates G K ∧ a ∉ K := by
  let K : Subgroup G := (⟨⟨F,hF1⟩,hFm⟩ : G →* A).ker
  have hk (b : G) : b ∈ K ↔ F b = 1 := Iff.rfl
  let f := fun b => ‖F b - 1‖
  have hf : Continuous f := (hcF.sub continuous_const).norm
  refine ⟨K,⟨isClosed_eq hcF continuous_const, {b | f b < 1/2}, isOpen_lt hf continuous_const,?_,?_⟩,?_⟩
  · intro b hb
    change ‖F b - 1‖ < (1:ℝ)/2
    rw [(hk b).mp hb,sub_self,norm_zero]
    norm_num
  · intro J hj b hb
    by_contra hn'
    have hp : 0 < f b := norm_pos_iff.mpr (sub_ne_zero.mpr (mt (hk b).mpr hn'))
    have hsub : (J.topologicalClosure : Set G) ⊆ {z | f z ≤ 1/2} :=
      closure_minimal (fun z hz => (show f z < 1/2 from hj hz).le) (isClosed_le hf continuous_const)
    obtain ⟨z,hz,hmx⟩ := J.isClosed_topologicalClosure.isCompact.exists_isMaxOn
      ⟨b,J.le_topologicalClosure hb⟩ hf.continuousOn
    have he := H2Proof.escape_norm (F z) (hsub hz) (hp.trans_le (hmx (J.le_topologicalClosure hb)))
    rw [← hFm] at he
    exact he.not_ge (hmx (J.topologicalClosure.mul_mem hz hz))
  · intro h
    exact hn ((hk a).mp h)

lemma separate (a : G) (ha : a ≠ 1) : ∃ K : Subgroup G, Isolates G K ∧ a ∉ K := by
  obtain ⟨V,i,j,k,l,F,hc,_,hf⟩ := H3Rep.rep a ha
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨g,hg⟩ := hf x hx
  have hn : F a ≠ 1 := by
    intro h
    apply hg
    rw [map_mul,map_mul,h,mul_one,← map_mul,mul_inv_cancel,map_one]
    rfl
  exact sep_ring F hc (map_one F) (map_mul F) a hn
end H3Proof
end
end

/-! ## Normality by connectedness -/
section
noncomputable section
namespace H3Proof
open Set Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma isolate_compact [CompactSpace G] {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, Isolates G K ∧ (K : Set G) ⊆ V := by
  classical
  let D := {x : G // x ∉ interior V}
  have hn (a : D) : a.val ≠ 1 := fun he =>
    a.property (he.symm ▸ mem_interior_iff_mem_nhds.mpr hv)
  choose L hl ha using fun a : D => separate a.val (hn a)
  choose U hu hlu hU using fun a => (hl a).2
  obtain ⟨s,hs⟩ := isOpen_interior.isClosed_compl.isCompact.elim_finite_subcover
    (fun a => (L a : Set G)ᶜ) (fun a => (hl a).1.isOpen_compl)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha ⟨x,hx⟩⟩)
  let K := ⨅ i ∈ s, L i
  have hk (x : G) : x ∈ K ↔ ∀ i ∈ s, x ∈ L i := by simp [K,Subgroup.mem_iInf]
  refine ⟨K,⟨?_,⋂ i ∈ s, U i,isOpen_biInter_finset (fun i _ => hu i),?_,?_⟩,?_⟩
  · have he : (K : Set G) = ⋂ i ∈ s, (L i : Set G) := by ext x; simpa using hk x
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => (hl i).1
  · intro x hx
    exact mem_iInter₂.mpr fun i hi => hlu i ((hk x).mp hx i hi)
  · intro J hj x hx
    exact (hk x).mpr fun i hi => hU i J (fun z hz => mem_iInter₂.mp (hj hz) i hi) hx
  · intro x hx
    by_contra h
    obtain ⟨i,hi,hn'⟩ := mem_iUnion₂.mp (hs (show x ∉ interior V from fun h' => h (interior_subset h')))
    exact hn' ((hk x).mp hx i hi)

variable [LocallyCompactSpace G]

lemma isolate {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧ Isolates G K := by
  obtain ⟨J,W,hc,hj,hw,ht⟩ := H2Proof.trapping hv
  replace ht : ∀ A : Subgroup G, (A : Set G) ⊆ interior W → A ≤ J := fun A h => ht A (h.trans interior_subset)
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hc
  obtain ⟨L,⟨hl,U,hu,hlu,hU⟩,hlw⟩ := isolate_compact
    ((continuous_subtype_val (p := fun x => x ∈ J)).continuousAt (x := (1 : J))
      (show interior W ∈ 𝓝 ((1 : J) : G) from interior_mem_nhds.mpr hw) :
      ((↑) : J → G) ⁻¹' interior W ∈ 𝓝 (1 : J))
  obtain ⟨T,ho,he⟩ := isOpen_induced_iff.mp hu
  let K := L.map J.subtype
  have hk : IsCompact (K : Set G) := hl.isCompact.image continuous_subtype_val
  refine ⟨K,hk,Subset.trans (Subgroup.map_subtype_le L) hj,hk.isClosed, T ∩ interior W,
    ho.inter isOpen_interior,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨show z ∈ ((↑) : J → G) ⁻¹' T from he.symm ▸ hlu hz,hlw hz⟩
  · intro A hA x hx
    have hAJ := ht A (fun y hy => (hA hy).2)
    have hAL : A.comap J.subtype ≤ L := by
      apply hU
      rw [← he]
      exact fun y hy => (hA hy).1
    exact ⟨⟨x,hAJ hx⟩,hAL (show (⟨x,hAJ hx⟩ : J) ∈ A.comap J.subtype from hx),rfl⟩

lemma isolated_normal [ConnectedSpace G] {K : Subgroup G} (hk : IsCompact (K : Set G))
    (hi : Isolates G K) : K.Normal := by
  obtain ⟨_,U,hu,hku,ht⟩ := hi
  have he : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ K, g*x*g⁻¹ ∈ K := by
    have hm : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ K, g*x*g⁻¹ ∈ U :=
      H2Proof.tube_one hk (P := fun g x => g*x*g⁻¹ ∈ U)
        (hu.preimage (by fun_prop)) (by simpa using (show ∀ x ∈ K, x ∈ U from fun _ h => hku h))
    filter_upwards [hm] with g hg
    have hs : K.map (MulAut.conj g).toMonoidHom ≤ K := by
      apply ht
      rintro _ ⟨x,hx,rfl⟩
      exact hg x hx
    exact fun x hx => hs ⟨x,hx,rfl⟩
  let N := Subgroup.normalizer (K : Set G)
  have ho : IsOpen (N : Set G) := by
    apply N.isOpen_of_mem_nhds (g := 1)
    have hin : Tendsto (fun x : G => x⁻¹) (𝓝 1) (𝓝 1) := by simpa using
      (continuous_inv.continuousAt (x := (1 : G))).tendsto
    filter_upwards [he,hin.eventually he] with g h h'
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    refine ⟨h x, fun hx => ?_⟩
    simpa [mul_assoc] using h' _ hx
  apply Subgroup.normalizer_eq_top_iff.mp
  exact SetLike.coe_injective (show (N : Set G) = univ from
    IsClopen.eq_univ ⟨N.isClosed_of_isOpen ho,ho⟩ ⟨1,N.one_mem⟩)

end H3Proof
end
end

/-! ## Torsion images and shifted determinants -/
section
open Set Function Module Topology
noncomputable section
namespace H3Rep
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

lemma movedeigen (T : End ℂ V) (hn : T ≠ 1) (ht : IsOfFinOrder T) :
    ∃ z : ℂ, z ≠ 1 ∧ T.HasEigenvalue z := by
  let W := LinearMap.range (T - 1)
  have hw : W ≠ ⊥ := by
    intro h
    exact hn (sub_eq_zero.mp (LinearMap.range_eq_bot.mp h))
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hs : ∀ x ∈ W, T x ∈ W := by
    rintro _ ⟨x,rfl⟩
    exact ⟨T x, by simp⟩
  obtain ⟨z,hz⟩ := (show End ℂ W from T.restrict hs).exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have hne : (v : V) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have he : T v = z • (v : V) := congrArg Subtype.val hv.apply_eq_smul
  refine ⟨z,?_,fun hh => hne (show (v : V) ∈ (⊥ : Submodule ℂ V) from
    hh ▸ (show (v : V) ∈ T.eigenspace z from End.mem_eigenspace_iff.mpr he))⟩
  rintro rfl
  rw [one_smul] at he
  obtain ⟨x,hx⟩ := v.property
  change T x - x = (v : V) at hx
  have hpow (m : ℕ) : (T^m) x = x + m • (v : V) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',End.mul_apply,ih,map_add,map_nsmul,he, succ_nsmul]
      rw [sub_eq_iff_eq_add.mp hx]
      abel
  obtain ⟨m,hm,hm'⟩ := ht.exists_pow_eq_one
  have hh := hpow m
  rw [hm', End.one_apply, left_eq_add] at hh
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hh
  exact hne ((smul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))

lemma det_count (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (z : ℂ) :
    {d : ℂ | ∃ T : End ℂ V, IsOfFinOrder T ∧ (T - z • (1 : End ℂ V)).det = d}.Countable := by
  let S := {x : ℂ | IsOfFinOrder (x+z)}
  have hs : S.Countable := by
    refine (countable_iUnion (fun n : ℕ => (Polynomial.finite_setOf_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos n) (1 : ℂ))).countable.image
        (fun x : ℂ => x-z))).mono ?_
    intro x hx
    obtain ⟨n,hn,he⟩ := IsOfFinOrder.exists_pow_eq_one hx
    cases n with
    | zero => omega
    | succ n =>
      exact mem_iUnion.mpr ⟨n,x+z,by simp [Polynomial.IsRoot.def,he],add_sub_cancel_right _ _⟩
  letI := hs.to_subtype
  refine (countable_range (fun l : Multiset S => (l.map (fun y => y.val)).prod)).mono ?_
  rintro _ ⟨T,ht,rfl⟩
  let A := T - z • (1 : End ℂ V)
  let l := A.charpoly.roots
  have hmem (b : ℂ) (hb : b ∈ l) : b ∈ S := by
    have he := (End.hasEigenvalue_iff_isRoot_charpoly A b).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic A).ne_zero).mp hb)
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have h : T v = (b+z) • v := by
      have h' : T v - z • v = b • v := hv.apply_eq_smul
      rw [add_smul,sub_eq_iff_eq_add.mp h']
    obtain ⟨n,hn,hn'⟩ := ht.exists_pow_eq_one
    have hp (i : ℕ) : (T ^ i) v = (b+z)^i • v := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ',End.mul_apply,ih,map_smul,h,smul_smul, pow_succ]
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,hn,smul_left_injective ℂ hv.2 ?_⟩
    dsimp only
    rw [← hp,hn',one_smul,End.one_apply]
  refine ⟨l.attach.map (fun b => (⟨b.val,hmem _ b.property⟩ : S)),?_⟩
  dsimp only
  rw [Multiset.map_map, End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits (T - z • (1 : End ℂ V)).charpoly)]
  exact congrArg Multiset.prod (Multiset.attach_map_val l)

lemma trivial {G : Type} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    (F : G →* (V →L[ℂ] V)) (hc : Continuous F) (ht : ∀ b, IsOfFinOrder (F b)) (a : G) :
    F a = 1 := by
  have ht' (b : G) : IsOfFinOrder (F b).toLinearMap := by
    obtain ⟨n,hn,h⟩ := (ht b).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← ContinuousLinearMap.coe_pow,h]; rfl⟩
  by_contra h
  obtain ⟨z,hz,he⟩ := movedeigen (F a).toLinearMap
    (fun hh => h (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hh x)) (ht' a)
  let f (b : G) := ‖(F b - z • (1 : V →L[ℂ] V)).det‖
  have hf : Continuous f := (ContinuousLinearMap.continuous_det.comp
    (hc.sub (continuous_const (y := z • (1 : V →L[ℂ] V))))).norm
  have hfa : f a = 0 := by
    change ‖LinearMap.det ((F a).toLinearMap - z • (1 : End ℂ V))‖ = 0
    obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ((Submodule.ne_bot_iff (LinearMap.ker ((F a).toLinearMap - z • (1 : End ℂ V)))).mpr
      ⟨x,show (F a).toLinearMap x - z • x = 0 from sub_eq_zero.mpr hx.apply_eq_smul,hx.2⟩), norm_zero]
  have h1 : 0 < f 1 := by
    apply norm_pos_iff.mpr
    rw [map_one]
    change LinearMap.det ((1 : End ℂ V) - z • (1 : End ℂ V)) ≠ 0
    intro hh
    obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hh)
    change x - z • x = 0 at hx
    exact hz (smul_left_injective ℂ hx0 (by simp only [one_smul,← sub_eq_zero.mp hx]))
  have hcnt : (range f).Countable := by
    refine ((det_count (V := V) z).image (fun d => ‖d‖)).mono ?_
    rintro _ ⟨b,rfl⟩
    exact ⟨_,⟨(F b).toLinearMap,ht' b,rfl⟩,rfl⟩
  have hI := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ 1) hf.continuousOn
  rw [image_univ,hfa] at hI
  exact h1.not_ge ((Cardinal.Real.Icc_countable_iff).mp (hcnt.mono hI))
end H3Rep
end
end

/-! ## Total disconnectedness of small compact subgroups -/
section
noncomputable section
namespace H3Proof
open Set Topology Filter NssCompact
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma profinite_image [CompactSpace G] [TotallyDisconnectedSpace G]
    {A : Type} [NormedRing A] [NormedSpace ℝ A] (F : G →* A) (hc : Continuous F) (b : G) :
    IsOfFinOrder (F b) := by
  let f := fun g => ‖F g - 1‖
  have hf : Continuous f := (hc.sub continuous_const).norm
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_lt hf (continuous_const (y := (1:ℝ)/2))) (by simp [f])
  have hn : ∀ x ∈ N, F x = 1 := by
    intro x hx
    by_contra h
    have hp : 0 < f x := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hcl : IsClosed (N : Set G) := N.toSubgroup.isClosed_of_isOpen N.isOpen
    obtain ⟨z,hz,hm⟩ := hcl.isCompact.exists_isMaxOn ⟨x,hx⟩ hf.continuousOn
    have he := H2Proof.escape_norm (F z) (show f z < 1/2 from hN hz).le (hp.trans_le (hm hx))
    rw [← map_mul] at he
    exact he.not_ge (hm (N.mul_mem hz hz))
  letI : Finite (G ⧸ N.toSubgroup) := inferInstanceAs (Finite (G ⧸ N.toOpenSubgroup.toSubgroup))
  let p := QuotientGroup.mk' N.toSubgroup
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (p b),orderOf_pos _,?_⟩
  rw [← map_pow]
  apply hn
  apply (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).mp
  change p _ = 1
  rw [map_pow,pow_orderOf_eq_one]

lemma all_cyclic_td [CompactSpace G]
    (hab : ∀ C : Subgroup G, IsCompact (C : Set G) → IsConnected (C : Set G) →
      (∀ x ∈ C, ∀ y ∈ C, x*y=y*x) → C = ⊥) : TotallyDisconnectedSpace G := by
  let D := Subgroup.connectedComponentOfOne G
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  haveI : ConnectedSpace D := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
  apply Subset.antisymm _ (singleton_subset_iff.mpr mem_connectedComponent)
  intro a ha
  by_contra h
  let u : D := ⟨a,ha⟩
  have hne : u ≠ 1 := fun he => h (congrArg Subtype.val he)
  obtain ⟨V,i,j,k,l,F,hc,_,hf⟩ := H3Rep.rep u hne
  have ht (b : D) : IsOfFinOrder (F b) := by
    let K := (Subgroup.zpowers b).topologicalClosure
    obtain ⟨hb,_,hk,hcom⟩ := cyclic_closure univ isCompact_univ (⊤ : Subgroup D) (subset_univ _) b trivial
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
    haveI : TotallyDisconnectedSpace K := by
      refine (totallyDisconnected_or_exists_connected_subgroup K hk hcom).resolve_right ?_
      rintro ⟨C,_,hne',hC,hd,hm⟩
      apply hne'
      apply (Subgroup.map_eq_bot_iff_of_injective C (show Function.Injective D.subtype from
        Subtype.val_injective)).mp
      apply hab
      · exact hC.image continuous_subtype_val
      · exact hd.image _ continuous_subtype_val.continuousOn
      · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact congrArg Subtype.val (hm x hx y hy)
    exact profinite_image (F.comp K.subtype) (hc.comp continuous_subtype_val) ⟨b,hb⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨g,hg⟩ := hf x hx
  exact hg (by rw [H3Rep.trivial F hc ht]; rfl)

lemma td_of_small {V : Set G}
    (hab : ∀ C : Subgroup G, IsCompact (C : Set G) → IsConnected (C : Set G) →
      (∀ x ∈ C, ∀ y ∈ C, x*y=y*x) → (C : Set G) ⊆ V → C = ⊥)
    (K : Subgroup G) (hc : IsCompact (K : Set G)) (hv : (K : Set G) ⊆ V) :
    TotallyDisconnectedSpace K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  apply all_cyclic_td
  intro C hC hd hm
  apply (Subgroup.map_eq_bot_iff_of_injective C (show Function.Injective K.subtype from
    Subtype.val_injective)).mp
  apply hab
  · exact hC.image continuous_subtype_val
  · exact hd.image _ continuous_subtype_val.continuousOn
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact congrArg Subtype.val (hm x hx y hy)
  · exact Subset.trans (Subgroup.map_subtype_le C) hv
end H3Proof
end
end

/-! ## The dyadic criterion -/
section
open Set Topology Filter
noncomputable section
namespace H3Proof
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma cutoff {C T : Set G} (hc : IsCompact C) (ho : IsOpen T)
    (f : ℕ → G → G) (hf : ∀ i, Continuous (f i))
    (h : ∀ x ∈ C, (∀ i, f i x ∈ C) → x ∈ T) :
    ∃ m : ℕ, ∀ x ∈ C, (∀ i ≤ m, f i x ∈ C) → x ∈ T := by
  by_contra! hn
  let t (m : ℕ) := (C ∩ Tᶜ) ∩ ⋂ i ≤ m, (f i) ⁻¹' C
  have ht (m) : IsClosed (t m) := (hc.isClosed.inter ho.isClosed_compl).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => hc.isClosed.preimage (hf i))
  have hm (i : ℕ) : t (i+1) ⊆ t i :=
    fun _ hx => ⟨hx.1,mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx.2 k (by omega)⟩
  have he (m) : (t m).Nonempty := by
    obtain ⟨x,hx,hp,hnx⟩ := hn m
    exact ⟨x,⟨hx,hnx⟩,mem_iInter₂.mpr hp⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hm he (hc.of_isClosed_subset (ht _) (fun _ h' => h'.1.1)) ht
  have hx' := (mem_iInter.mp hx 0).1
  exact hx'.2 (h x hx'.1 (fun i => mem_iInter₂.mp (mem_iInter.mp hx i).2 i le_rfl))

lemma split_nat (m n : ℕ) (hn : 0 < n) :
    ∃ k q r : ℕ, n = 2^k*q + r ∧ q ≤ 2*(m+1) ∧ r*m < n := by
  let k := (n/(m+1)).log2
  let p := 2^k
  have hp : 0 < p := by unfold p; positivity
  refine ⟨k,n/p,n%p,(Nat.div_add_mod n p).symm,?_,?_⟩
  · have h : n/(m+1) < p*2 := by unfold p k; rw [← pow_succ]; exact Nat.lt_log2_self
    have h' := (Nat.div_lt_iff_lt_mul (by omega : 0 < m+1)).mp h
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    convert h' using 1
    ring
  · by_cases h : n/(m+1) = 0
    · simpa [p,k,h,Nat.mod_one] using hn
    have hle : p*(m+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < m+1)).mp
      (Nat.log2_self_le h)
    have hr := Nat.mod_lt n hp
    nlinarith

lemma finite_powers {B : Set G} (hb : B ∈ 𝓝 (1 : G)) (m : ℕ) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ q ≤ m, x ^ q ∈ B := by
  induction m with
  | zero => simp [mem_of_mem_nhds hb]
  | succ m ih =>
    have hp : ∀ᶠ x in 𝓝 (1 : G), x^(m+1) ∈ B :=
      (continuous_id.pow (m+1)).continuousAt.eventually (by simpa using hb)
    filter_upwards [ih,hp] with x hx hx' q hq
    rcases Nat.eq_or_lt_of_le hq with rfl|hl
    · exact hx'
    exact hx q (by omega)

variable [LocallyCompactSpace G]
lemma dyadic {K : Subgroup G} (hk : IsCompact (K : Set G)) (hi : Isolates G K) :
    ∃ D ∈ 𝓝 (1 : G), ∀ x : G, (∀ i : ℕ, x^(2^i : ℕ) ∈ D) → x ∈ K := by
  obtain ⟨_,U,hu,hku,hmax⟩ := hi
  obtain ⟨W,ho,hkw,hw,hc⟩ := exists_open_between_and_isCompact_closure hk
    (hu.inter (hu.preimage continuous_inv)) (fun x hx => ⟨hku hx,hku (K.inv_mem hx)⟩)
  let C := closure W
  have hcyc (x : G) (h : ∀ n : ℕ, x^n ∈ C) : x ∈ K := by
    apply hmax (Subgroup.zpowers x) _ (Subgroup.mem_zpowers x)
    rintro _ ⟨n,rfl⟩
    cases n with
    | ofNat n => simpa using (hw (h n)).1
    | negSucc n =>
      dsimp only
      rw [zpow_negSucc]
      exact (hw (h (n+1))).2
  obtain ⟨B,T,hB,hT,h1,hkt,hbt⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : G))) hk (ho.preimage (continuous_fst.mul continuous_snd))
    (by rintro ⟨x,y⟩ ⟨hx,hy⟩; change x = 1 at hx; change x*y ∈ W; simpa [hx] using hkw hy)
  obtain ⟨m,hm⟩ := cutoff hc hT (fun i : ℕ => fun x => x^i)
    (fun i => continuous_id.pow i) (fun x _ h => hkt (hcyc x h))
  let D := {y : G | ∀ q ≤ 2*(m+1+1), y^q ∈ B}
  refine ⟨D,finite_powers (hB.mem_nhds (h1 rfl)) _,fun x hx => hcyc x ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn,pow_zero]; exact subset_closure (hkw K.one_mem)
    obtain ⟨k,q,r,he,hq,hr⟩ := split_nat (m+1) n (Nat.pos_of_ne_zero hn)
    have hr' : ∀ i ≤ m, (x^r)^i ∈ C := by
      intro i h
      rw [← pow_mul]
      exact ih _ (lt_of_le_of_lt (Nat.mul_le_mul_left r (show i ≤ m+1 by omega)) hr)
    have hrc : x^r ∈ C := ih r (by nlinarith)
    rw [he,pow_add,pow_mul]
    exact subset_closure (hbt (mk_mem_prod (hx k q hq) (hm _ hrc hr')))
end H3Proof
end
end

/-! ## Local injectivity of squaring -/
section
open Set Topology Filter Function
noncomputable section
namespace H3Proof
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma no_involution {U : Set G} (hu : U ∈ 𝓝 (1 : G))
    (hp : ∀ z : G, (orderOf z).Prime → ¬ ((Subgroup.zpowers z : Set G) ⊆ U))
    {x : G} (hx : x ∈ U) (he : x = x⁻¹) : x = 1 := by
  by_contra hn
  have h2 : x^2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr he
  have hord : orderOf x = 2 := orderOf_eq_prime h2 hn
  apply hp x (by rw [hord]; exact Nat.prime_two)
  intro y hy
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← zpow_mod_orderOf,hord]
  rcases (show k % (↑(2 : ℕ) : ℤ) = 0 ∨ k % (↑(2 : ℕ) : ℤ) = 1 by omega) with h|h
  · rw [h,zpow_zero]; exact mem_of_mem_nhds hu
  rw [h,zpow_one]; exact hx

lemma central [ConnectedSpace G] {K : Subgroup G} [K.Normal] [TotallyDisconnectedSpace K]
    {z : G} (hz : z ∈ K) (y : G) : y*z*y⁻¹ = z := by
  let f (g : G) : K := ⟨g*z*g⁻¹,Subgroup.Normal.conj_mem inferInstance _ hz _⟩
  have hf : Continuous f := by unfold f; fun_prop
  simpa [f] using congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous f hf y 1)

lemma sq_inj [ConnectedSpace G] [LocallyCompactSpace G] {K : Subgroup G} [K.Normal]
    [TotallyDisconnectedSpace K] {D : Set G} (hd : D ∈ 𝓝 (1 : G))
    (hdy : ∀ x : G, (∀ i : ℕ, x^(2^i : ℕ) ∈ D) → x ∈ K)
    {U : Set G} (hu : U ∈ 𝓝 (1 : G)) (he : ∀ z ∈ U, z = z⁻¹ → z = 1) :
    ∃ W ∈ 𝓝 (1 : G), InjOn (fun x : G => x^2) W := by
  obtain ⟨O,hO,hO1,hOV,hcomp⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1:G))) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hd hu)))
  let C := closure O
  have hc : C ∈ 𝓝 (1 : G) := mem_of_superset (hO.mem_nhds (hO1 rfl)) subset_closure
  have hsub : C ⊆ D ∩ U := hOV.trans interior_subset
  have hh : ∀ᶠ y in 𝓝 (1 : G), ∀ z ∈ C, y*z*y⁻¹ ≠ z⁻¹ ∨ z^2 ∈ interior C := by
    apply H2Proof.tube_one hcomp
    · exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).union
        (isOpen_interior.preimage (by fun_prop))
    intro z hz
    by_cases h : 1*z*(1:G)⁻¹ = z⁻¹
    · have h1 := he z (hsub hz).2 (by simpa using h)
      exact Or.inr (by simpa [h1] using mem_interior_iff_mem_nhds.mpr hc)
    exact Or.inl h
  obtain ⟨A,ha,B,hb,hab⟩ := mem_nhds_prod_iff.mp
    (show {p : G × G | p.1*p.2⁻¹ ∈ C} ∈ 𝓝 ((1:G),1) from
      (continuous_fst.mul continuous_snd.inv).continuousAt (by simpa using hc))
  refine ⟨A ∩ B ∩ {y | ∀ z ∈ C, y*z*y⁻¹ ≠ z⁻¹ ∨ z^2 ∈ interior C},
    inter_mem (inter_mem ha hb) hh,?_⟩
  intro x hx y hy hxy
  let z := x*y⁻¹
  have hzc : z ∈ C := hab (mk_mem_prod hx.1.1 hy.1.2)
  have hinv : y*z*y⁻¹ = z⁻¹ := by
    change x^2 = y^2 at hxy
    have h : x*y⁻¹ = x⁻¹*y := by
      rw [eq_inv_mul_iff_mul_eq,← mul_assoc, mul_inv_eq_iff_eq_mul,← sq,← sq,hxy]
    calc
      _ = y*(x⁻¹*y)*y⁻¹ := by rw [show z = _ from h]
      _ = z⁻¹ := by unfold z; group
  have hpow (i : ℕ) : z^(2^i : ℕ) ∈ C := by
    induction i with
    | zero => simpa using hzc
    | succ i ih =>
      have hv : MulAut.conj y z = z⁻¹ := hinv
      have h' : MulAut.conj y (z^(2^i : ℕ)) = (z^(2^i : ℕ))⁻¹ := by rw [map_pow,hv,inv_pow]
      rw [pow_succ,pow_mul]
      exact interior_subset ((hy.2 _ ih).resolve_left fun h => h h')
  have hzk : z ∈ K := hdy z (fun i => (hsub (hpow i)).1)
  have hz1 := he z (hsub hzc).2 ((central hzk y).symm.trans hinv)
  exact mul_inv_eq_one.mp hz1
end H3Proof
end
end

/-! ## A local square root -/
section
open Set Topology Filter Function
noncomputable section
namespace H3Proof
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma local_root (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    {W : Set G} (hw : W ∈ 𝓝 (1 : G)) (hi : InjOn (fun x : G => x^2) W) :
    ∃ (r : G → G) (S : Set G), S ∈ 𝓝 (1 : G) ∧ ContinuousOn r S ∧
      r 1 = 1 ∧ ∀ x ∈ S, (r x)^2 = x := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : G)
  let f : G → G := fun x => x^2
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : f 1 = 1 := one_pow _
  have h1s : (1 : G) ∈ e.source := mem_chart_source _ _
  let B := (interior W ∩ e.source) ∩ f ⁻¹' e.source
  have hb : IsOpen B := (isOpen_interior.inter e.open_source).inter (e.open_source.preimage hf)
  have hb1 : (1:G) ∈ B :=
    ⟨⟨mem_interior_iff_mem_nhds.mpr hw,h1s⟩,show f 1 ∈ e.source by rwa [h1]⟩
  have hib : InjOn f B := hi.mono (fun _ hx => interior_subset hx.1.1)
  have hopen (A : Set G) (ha : IsOpen A) (hab : A ⊆ B) : IsOpen (f '' A) := by
    have has : A ⊆ e.source := fun _ hx => (hab hx).1.2
    have hfs : MapsTo f A e.source := fun _ hx => (hab hx).2
    let g := e ∘ f ∘ e.symm
    have hta : e '' A ⊆ e.target := image_subset_iff.mpr (fun _ hx => e.map_source (has hx))
    have hsa : MapsTo e.symm (e '' A) A := by
      rintro _ ⟨x,hx,rfl⟩
      rwa [e.left_inv (has hx)]
    have hg : ContinuousOn g (e '' A) := e.continuousOn.comp
      (hf.continuousOn.comp (e.symm.continuousOn.mono hta) hsa) (hfs.comp hsa)
    have hgi : InjOn g (e '' A) :=
      e.injOn.comp ((hib.mono hab).comp (e.symm.injOn.mono hta) hsa) (hfs.comp hsa)
    have ho := OMAIDom.isOpen_image g _ (e.isOpen_image_of_subset_source ha has) hg hgi
    have hback {T : Set G} (hs : T ⊆ e.source) : e.symm '' (e '' T) = T := e.symm_image_image_of_subset_source hs
    have he : g '' (e '' A) = e '' (f '' A) := by
      rw [show g = e ∘ f ∘ e.symm from rfl, image_comp,image_comp,hback has]
    rw [he] at ho
    have hh := e.isOpen_image_symm_of_subset_target ho
      (image_subset_iff.mpr (fun _ hx => e.map_source (image_subset_iff.mpr hfs hx)))
    rwa [hback (image_subset_iff.mpr hfs)] at hh
  have hS : f '' B ∈ 𝓝 (1:G) := (hopen _ hb (Subset.refl _)).mem_nhds ⟨1,hb1,h1⟩
  let r := invFunOn f B
  have hl (x : G) (hx : x ∈ B) : r (f x) = x := hib.leftInvOn_invFunOn hx
  refine ⟨r,f '' B,hS,?_,by simpa only [h1] using hl 1 hb1,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply ContinuousAt.continuousWithinAt
    change Tendsto r (𝓝 (f x)) (𝓝 (r (f x)))
    rw [hl x hx]
    apply tendsto_def.mpr
    intro U hu
    obtain ⟨T,htu,ht,hxt⟩ := mem_nhds_iff.mp hu
    refine mem_of_superset ((hopen (T ∩ B) (ht.inter hb) inter_subset_right).mem_nhds
      ⟨x,⟨hxt,hx⟩,rfl⟩) ?_
    rintro _ ⟨y,hy,rfl⟩
    exact show r (f y) ∈ U by rw [hl y hy.2]; exact htu hy.1
  · rintro _ ⟨x,hx,rfl⟩
    rw [hl x hx]
end H3Proof
end
end

/-! ## Connected root images and exclusion -/
section
open Set Topology Filter Function
noncomputable section
namespace H3Proof
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {K : Subgroup G} [CompactSpace K] [TotallyDisconnectedSpace K]

lemma split_kernel {A : Set G} (ha : A ∈ 𝓝 (1 : G)) (K : Subgroup G)
    [CompactSpace K] [TotallyDisconnectedSpace K] :
    ∃ U V : Set G, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ 1 ∈ U ∧ U ⊆ A ∧
      (K : Set G) ⊆ U ∪ V := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_interior.preimage (continuous_subtype_val (p := fun x => x ∈ K)))
    (show (1 : K) ∈ ((↑) : K → G) ⁻¹' interior A from mem_interior_iff_mem_nhds.mpr ha)
  let S := ((↑) : K → G) '' (N : Set K)
  let T := ((↑) : K → G) '' (N : Set K)ᶜ
  have hs : IsCompact S := (N.toSubgroup.isClosed_of_isOpen N.isOpen).isCompact.image continuous_subtype_val
  have ht : IsCompact T := N.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  have hsub : S ⊆ interior A ∩ Tᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hN hx,?_⟩
    rintro ⟨y,hy,he⟩
    exact hy ((Subtype.ext he : y = x).symm ▸ hx)
  obtain ⟨U,hu,hsu,hcl,_⟩ := exists_open_between_and_isCompact_closure hs
    (isOpen_interior.inter ht.isClosed.isOpen_compl) hsub
  refine ⟨U,(closure U)ᶜ,hu,isClosed_closure.isOpen_compl,
    disjoint_compl_right.mono_left subset_closure,hsu ⟨1,N.one_mem,rfl⟩,
    fun x hx => interior_subset (hcl (subset_closure hx)).1,?_⟩
  intro x hx
  by_cases hh : (⟨x,hx⟩ : K) ∈ N
  · exact Or.inl (hsu ⟨⟨x,hx⟩,hh,rfl⟩)
  exact Or.inr (fun h => (hcl h).2 ⟨⟨x,hx⟩,hh,rfl⟩)

lemma shrink {C : Set G} (hc : IsCompact C)
    (hk : ∀ x : G, (∀ i : ℕ, x^(2^i : ℕ) ∈ C) → x ∈ K) {A : Set G} (ha : A ∈ 𝓝 (1:G)) :
    ∃ m : ℕ, ∀ E : Set G, IsPreconnected E → 1 ∈ E →
      (∀ x ∈ E, ∀ i ≤ m, x^(2^i : ℕ) ∈ C) → E ⊆ A := by
  obtain ⟨U,V,hu,hv,hd,h1,hua,hku⟩ := split_kernel ha K
  obtain ⟨m,hm⟩ := cutoff hc (hu.union hv) (fun i : ℕ => fun x => x^(2^i : ℕ))
    (fun i => continuous_id.pow _) (fun x _ h => hku (hk x h))
  refine ⟨m,fun E he he1 hE => Subset.trans ?_ hua⟩
  apply he.subset_left_of_subset_union hu hv hd _ ⟨1,he1,h1⟩
  intro x hx
  exact hm x (by simpa using hE x hx 0 (Nat.zero_le m)) (hE x hx)

lemma root_iterations {r : G → G} {S E C : Set G} (hs : C ⊆ S)
    (hr : ∀ x ∈ S, (r x)^2 = x) (n : ℕ)
    (h : ∀ j < n, MapsTo r^[j] E C) (x : G) (hx : x ∈ E) :
    ∀ i ≤ n, (r^[n] x)^(2^i : ℕ) = r^[n-i] x := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h1 : n-i = n-(i+1)+1 := by omega
    rw [pow_succ,pow_mul,ih (by omega),h1,iterate_succ_apply']
    exact hr _ (hs (h _ (by omega) hx))

lemma roots_shrink [LocallyConnectedSpace G] {r : G → G} {S D : Set G}
    (hd : D ∈ 𝓝 (1 : G)) (hdy : ∀ x : G, (∀ i : ℕ, x^(2^i : ℕ) ∈ D) → x ∈ K)
    (hs : S ∈ 𝓝 (1:G)) (hr : ContinuousOn r S) (h1 : r 1 = 1)
    (he : ∀ x ∈ S, (r x)^2 = x) :
    ∃ E ∈ 𝓝 (1:G), (∀ n : ℕ, MapsTo r^[n] E D) ∧
      (∀ n : ℕ, ∀ x ∈ E, ∀ i ≤ n, (r^[n] x)^(2^i : ℕ) = r^[n-i] x) ∧
      ∀ A ∈ 𝓝 (1:G), ∃ n : ℕ, MapsTo r^[n] E A := by
  obtain ⟨O,ho,hO,hcl,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1:G))) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hd hs)))
  let C := closure O
  have hcn : C ∈ 𝓝 (1:G) := mem_of_superset (ho.mem_nhds (hO rfl)) subset_closure
  have hcd : C ⊆ D := fun _ hx => (interior_subset (hcl hx)).1
  have hcs : C ⊆ S := fun _ hx => (interior_subset (hcl hx)).2
  have hk (x : G) (h : ∀ i : ℕ, x^(2^i : ℕ) ∈ C) : x ∈ K :=
    hdy x fun i => hcd (h i)
  have ht : Tendsto r (𝓝 1) (𝓝 1) := by simpa only [h1] using (hr.continuousAt hs).tendsto
  let A := C ∩ r ⁻¹' C
  have ha : A ∈ 𝓝 (1:G) := inter_mem hcn (ht hcn)
  obtain ⟨m,hm⟩ := shrink hc hk ha
  have hearly : ∀ᶠ x in 𝓝 (1:G), ∀ j ∈ Iic m, r^[j] x ∈ A := by
    apply (eventually_all_finite (finite_Iic m)).mpr
    intro j _
    exact (ht.iterate j).eventually ha
  obtain ⟨E,hE,hoE,hE1,hconn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace G) 1 _ hearly
  have hfix (j : ℕ) : r^[j] 1 = 1 := iterate_fixed h1 j
  have hall (n : ℕ) : ContinuousOn r^[n] E ∧ MapsTo r^[n] E A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hp : ∀ j < n, MapsTo r^[j] E C := fun j hj _ hx => ((ih j hj).2 hx).1
      have hcur : ContinuousOn r^[n] E ∧ MapsTo r^[n] E C := by
        cases n with
        | zero => exact ⟨continuousOn_id,fun x hx => (hE hx 0 (Nat.zero_le m)).1⟩
        | succ n =>
          rw [iterate_succ']
          exact ⟨hr.comp (ih n (by omega)).1 (fun _ hx => hcs (hp n (by omega) hx)),
            fun x hx => ((ih n (by omega)).2 hx).2⟩
      refine ⟨hcur.1,?_⟩
      by_cases hn : n ≤ m
      · exact fun _ hx => hE hx n hn
      apply image_subset_iff.mp
      apply hm _ (hconn.isPreconnected.image _ hcur.1) ⟨1,hE1,hfix n⟩
      rintro _ ⟨x,hx,rfl⟩ i hi
      rw [root_iterations hcs he n hp x hx i (by omega)]
      by_cases h : i = 0
      · simpa [h] using hcur.2 hx
      exact hp _ (by omega) hx
  have hc' (j : ℕ) : MapsTo r^[j] E C := fun _ hx => ((hall j).2 hx).1
  have heq (n : ℕ) (x : G) (hx : x ∈ E) :=
    root_iterations hcs he n (fun j _ => hc' j) x hx
  refine ⟨E,hoE.mem_nhds hE1,fun n _ hx => hcd (hc' n hx),
    heq,?_⟩
  intro B hb
  obtain ⟨j,hj⟩ := shrink hc hk hb
  refine ⟨j,image_subset_iff.mp (hj _ (hconn.isPreconnected.image _ (hall j).1)
    ⟨1,hE1,hfix j⟩ ?_)⟩
  rintro _ ⟨x,hx,rfl⟩ i hi
  rw [heq j x hx i hi]
  exact hc' _ hx
end H3Proof
end

namespace H3Proof
open Set Topology Filter Function
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G]

lemma manifold_nss (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] :
    ∃ B ∈ 𝓝 (1 : G), ∀ J : Subgroup G, (J : Set G) ⊆ B → J = ⊥ := by
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) G
  letI : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) G
  obtain ⟨U,hu,hp⟩ := H3Newman n G
  obtain ⟨V,hv,hab⟩ := h2checked n G
  obtain ⟨K,hK,hkv,hi⟩ := isolate hv
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : TotallyDisconnectedSpace K := td_of_small hab K hK hkv
  haveI : K.Normal := isolated_normal hK hi
  obtain ⟨D,hd,hdy⟩ := dyadic hK hi
  obtain ⟨W,hw,hinj⟩ := sq_inj hd hdy hu (fun _ hx => no_involution hu hp hx)
  obtain ⟨r,S,hs,hr,h1,he⟩ := local_root n hw hinj
  obtain ⟨E,he1,hstay,hinv,hsh⟩ := roots_shrink hd hdy hs hr h1 he
  refine ⟨E ∩ D,inter_mem he1 hd,?_⟩
  intro J hj
  apply le_bot_iff.mp
  intro x hx
  have hxe := (hj hx).1
  have hxd (m : ℕ) : x^m ∈ D := (hj (J.pow_mem hx m)).2
  have hxk := hdy x (fun i => hxd _)
  let a : K := ⟨x,hxk⟩
  by_contra h
  have hne : a ≠ 1 := fun hh => h (show x = 1 from congrArg Subtype.val hh)
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := a)).isOpen_compl (by simpa using hne.symm)
  obtain ⟨A,ha,haN⟩ := isOpen_induced_iff.mp N.isOpen
  have ha1 : (1 : G) ∈ A := show (1 : K) ∈ ((↑) : K → G) ⁻¹' A by
    rw [haN]; exact N.one_mem
  obtain ⟨m,hm⟩ := hsh A (ha.mem_nhds ha1)
  have hroot : r^[m] x ∈ K := by
    apply hdy
    intro i
    by_cases hle : i ≤ m
    · rw [hinv m x hxe i hle]
      exact hstay _ hxe
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
    rw [pow_add,pow_mul,hinv m x hxe m le_rfl,Nat.sub_self,iterate_zero_apply]
    exact hxd _
  let b : K := ⟨r^[m] x,hroot⟩
  have hb : b ∈ N := by
    change b ∈ (N.toOpenSubgroup : Set K)
    rw [← haN]
    exact hm hxe
  have hba : b^(2^m : ℕ) = a := Subtype.ext (by simpa using hinv m x hxe m le_rfl)
  exact (hN (hba ▸ N.pow_mem hb (2^m : ℕ) : a ∈ N)) rfl
end H3Proof

end
