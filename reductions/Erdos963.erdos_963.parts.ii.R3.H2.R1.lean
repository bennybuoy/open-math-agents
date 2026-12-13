import OMAReductions.R_Erdos963_erdos_963_parts_ii_R3

namespace OMA.R_Erdos963_erdos_963_parts_ii_R3_H2_R1

open Finset

/-- A value outside the difference set of the subset sums extends the set. -/
def H1 : Prop :=
  ∀ (B : Finset ℝ) (x : ℝ), AddDissociated (B : Set ℝ) →
    (∀ s ⊆ B, ∀ t ⊆ B, x + ∑ y ∈ s, y ≠ ∑ y ∈ t, y) →
    AddDissociated (↑(insert x B : Finset ℝ) : Set ℝ)

/-- The single starting size. -/
def H2 : Prop :=
  ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) → P.card = 64 →
    ∃ B ⊆ P, B.card = 7 ∧ AddDissociated (B : Set ℝ)

/-- In the remaining case every half contains a dissociated k-set,
and even the lightest such set weighs at least the largest point.
Find a k-set whose subset sum differences miss a point of P. -/
def H3 : Prop :=
  ∀ (k : ℕ) (P : Finset ℝ), 7 ≤ k → (∀ x ∈ P, 0 < x) → P.card = 2 ^ k →
    (∀ Q ⊆ P, Q.card = 2 ^ (k - 1) →
      ∃ B ⊆ Q, B.card = k ∧ AddDissociated (B : Set ℝ)) →
    (∀ B ⊆ P, B.card = k → AddDissociated (B : Set ℝ) →
      ∀ x ∈ P, x ≤ ∑ y ∈ B, y) →
    ∃ B ⊆ P, B.card = k ∧ AddDissociated (B : Set ℝ) ∧
      ∃ x ∈ P, ∀ s ⊆ B, ∀ t ⊆ B, x + ∑ y ∈ s, y ≠ ∑ y ∈ t, y

lemma extension : H1 := by
  classical
  intro B x hd hm
  by_contra hn
  obtain ⟨s, t, hs, ht, hst, hne, he⟩ :=
    not_addDissociated_iff_exists_disjoint.1 hn
  rw [coe_subset] at hs ht
  by_cases hx : x ∈ s
  · exact hm _ (subset_insert_iff.1 hs) _
      ((subset_insert_iff_of_notMem (disjoint_left.1 hst hx)).1 ht)
      ((add_sum_erase s _ hx).trans he)
  rw [subset_insert_iff_of_notMem hx] at hs
  by_cases hy : x ∈ t
  · exact hm _ (subset_insert_iff.1 ht) _ hs ((add_sum_erase t _ hy).trans he.symm)
  rw [subset_insert_iff_of_notMem hy] at ht
  exact hne (hd (coe_subset.2 hs) (coe_subset.2 ht) he)

theorem main : H1 → H2 → H3 → OMA.R_Erdos963_erdos_963_parts_ii_R3.H2 := by
  classical
  intro extend base step
  have aux : ∀ k : ℕ, 6 ≤ k → ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      P.card = 2 ^ k → ∃ B ⊆ P, B.card = k + 1 ∧ AddDissociated (B : Set ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact base
    | succ n hn ih =>
      intro P hp hc
      have half : ∀ Q ⊆ P, Q.card = 2 ^ (n + 1 - 1) →
          ∃ B ⊆ Q, B.card = n + 1 ∧ AddDissociated (B : Set ℝ) :=
        fun Q hQ => ih Q (fun x hx => hp x (hQ hx))
      have miss : ∃ B ⊆ P, B.card = n + 1 ∧ AddDissociated (B : Set ℝ) ∧
          ∃ x ∈ P, ∀ s ⊆ B, ∀ t ⊆ B, x + ∑ y ∈ s, y ≠ ∑ y ∈ t, y := by
        by_cases h : ∀ B ⊆ P, B.card = n + 1 → AddDissociated (B : Set ℝ) →
            ∀ x ∈ P, x ≤ ∑ y ∈ B, y
        · exact step _ P (by omega) hp hc half h
        push Not at h
        obtain ⟨B, hb, hsize, hd, x, hx, hlt⟩ := h
        refine ⟨B, hb, hsize, hd, x, hx, ?_⟩
        intro s hs t ht
        have h₁ : 0 ≤ ∑ y ∈ s, y := sum_nonneg fun y hy => (hp y (hb (hs hy))).le
        have h₂ : ∑ y ∈ t, y ≤ ∑ y ∈ B, y :=
          sum_le_sum_of_subset_of_nonneg ht fun y hy _ => (hp y (hb hy)).le
        linarith
      obtain ⟨B, hb, hsize, hd, x, hx, hm⟩ := miss
      have hxB : x ∉ B := by
        intro h
        exact hm ∅ (empty_subset _) {x} (singleton_subset_iff.2 h) (by simp)
      exact ⟨insert x B, insert_subset_iff.2 ⟨hx, hb⟩,
        by rw [card_insert_of_notMem hxB, hsize], extend B x hd hm⟩
  intro P hp hc
  have hk : 6 ≤ Nat.log 2 P.card := Nat.le_log_of_pow_le (by decide) hc
  obtain ⟨Q, hQ, hsize⟩ := exists_subset_card_eq (Nat.pow_log_le_self 2 (by omega : P.card ≠ 0))
  obtain ⟨B, hb, he, hd⟩ := aux _ hk Q (fun x hx => hp x (hQ hx)) hsize
  exact ⟨B, hb.trans hQ, he.ge, hd⟩

end OMA.R_Erdos963_erdos_963_parts_ii_R3_H2_R1
