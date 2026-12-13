import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2

namespace OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R2

open Finset

private lemma extend_set {C B : Finset ℤ} {a : ℤ} (hb : B ⊆ C)
    (hd : AddDissociated (B : Set ℤ))
    (ha : ¬ ∃ s ⊆ C, ∃ t ⊆ C, a = (∑ x ∈ s, x) - ∑ x ∈ t, x) :
    AddDissociated ((insert a B : Finset ℤ) : Set ℤ) := by
  have impossible (t u : Finset ℤ) (ht : t ⊆ insert a B) (hu : u ⊆ insert a B)
      (hdis : Disjoint t u) (he : (∑ x ∈ t, x) = ∑ x ∈ u, x) (hat : a ∈ t) : False := by
    apply ha
    refine ⟨u, ((subset_insert_iff_of_notMem (disjoint_left.mp hdis hat)).mp hu).trans hb,
      t.erase a, (subset_insert_iff.mp ht).trans hb, ?_⟩
    rw [← he, ← add_sum_erase t _ hat, add_sub_cancel_right]
  by_contra hbad
  obtain ⟨t, u, ht, hu, hdis, hne, he⟩ :=
    not_addDissociated_iff_exists_disjoint.mp hbad
  rw [coe_subset] at ht hu
  by_cases hat : a ∈ t
  · exact impossible t u ht hu hdis he hat
  by_cases hau : a ∈ u
  · exact impossible u t hu ht hdis.symm he.symm hau
  exact hne (hd (coe_subset.mpr ((subset_insert_iff_of_notMem hat).mp ht))
    (coe_subset.mpr ((subset_insert_iff_of_notMem hau).mp hu)) he)

/-- Finite integer model. A rational linear functional separating the finitely
many points, followed by clearing denominators on A, suffices. -/
def H1 : Prop :=
  ∀ A : Finset ℝ, ∃ f : ℝ → ℤ, Set.InjOn f (A : Set ℝ) ∧
    ∀ s ⊆ A, ∀ t ⊆ A, (∑ x ∈ s, x) = ∑ x ∈ t, x →
      (∑ x ∈ s, f x) = ∑ x ∈ t, f x

/-- Only exact powers of two in the integers for which every half
represents every original element by a difference of two subset sums. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ A : Finset ℤ, A.card = 2 ^ (k + 1) →
    (∀ C ⊆ A, C.card = 2 ^ k → ∀ a ∈ A,
      ∃ s ⊆ C, ∃ t ⊆ C, a = (∑ x ∈ s, x) - ∑ x ∈ t, x) →
    ∃ B ⊆ A, k + 1 ≤ B.card ∧ AddDissociated (B : Set ℤ)

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R2.H2 := by
  intro model core k A hn
  have integer_case (k : ℕ) (A : Finset ℤ) (hc : A.card = 2 ^ k) :
      ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℤ) := by
    induction k generalizing A with
    | zero => exact ⟨∅, empty_subset _, Nat.zero_le _, by simp⟩
    | succ k ih =>
      by_cases hr : ∀ C ⊆ A, C.card = 2 ^ k → ∀ a ∈ A,
          ∃ s ⊆ C, ∃ t ⊆ C, a = (∑ x ∈ s, x) - ∑ x ∈ t, x
      · exact core k A hc hr
      simp only [not_forall, _root_.not_imp] at hr
      obtain ⟨C, hC, hn, a, ha, hm⟩ := hr
      obtain ⟨B, hb, hk, hd⟩ := ih C hn
      have hab : a ∉ B := fun haB =>
        hm ⟨{a}, singleton_subset_iff.mpr (hb haB), ∅, empty_subset _, by simp⟩
      refine ⟨insert a B, insert_subset_iff.mpr ⟨ha, hb.trans hC⟩, ?_, extend_set hb hd hm⟩
      rw [card_insert_of_notMem hab]
      exact Nat.succ_le_succ hk
  obtain ⟨D, hD, hc⟩ := exists_subset_card_eq hn
  obtain ⟨f, hi, hs⟩ := model D
  obtain ⟨E, he, hk, hd⟩ := integer_case k (D.image f)
    ((card_image_of_injOn hi).trans hc)
  obtain ⟨B, hb, rfl⟩ := subset_image_iff.mp he
  refine ⟨B, hb.trans hD, hk.trans card_image_le, ?_⟩
  intro s hsb t htb heq
  have h₁ : s ⊆ B := coe_subset.mp hsb
  have h₂ : t ⊆ B := coe_subset.mp htb
  have h₃ := h₁.trans hb
  have h₄ := h₂.trans hb
  apply (image_eq_image_iff_of_injOn hi h₃ h₄).mp
  apply hd (coe_subset.mpr (image_subset_image h₁)) (coe_subset.mpr (image_subset_image h₂))
  change (∑ x ∈ s.image f, x) = ∑ x ∈ t.image f, x
  rw [sum_image (hi.mono (coe_subset.mpr h₃)), sum_image (hi.mono (coe_subset.mpr h₄))]
  exact hs s h₃ t h₄ heq

end OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R2
