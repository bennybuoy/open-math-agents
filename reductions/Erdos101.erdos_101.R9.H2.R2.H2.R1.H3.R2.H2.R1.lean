import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R2

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R2_H2_R1

open scoped Classical

/-- Retain each vertex independently with probability one half.
Each incidence survives as the sole retained vertex of its edge with
probability at least one sixteenth. -/
def H1 : Prop :=
  ∀ (α β : Type) (T : Finset α) (L : Finset β) (I : β → α → Prop) (d : ℝ),
    (∀ l ∈ L, (T.filter (I l)).card ≤ 4) →
    (∀ p ∈ T, d ≤ (L.filter (fun l => I l p)).card) →
    ∃ U ⊆ T, ∃ K ⊆ L, (∀ l ∈ K, (U.filter (I l)).card = 1) ∧
      d * T.card ≤ 16 * (K.card : ℝ)

/-- Subquadratic count of trisecants of the complement of the centers
whose fourth point is a center with a full row and column. -/
def H2 : Prop :=
  let I := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ P U K : Finset (ℝ × ℝ),
    M ≤ P.card → U ⊆ P →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (I l)).card ≤ 4) →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z ∈ P,
      (z.1 = x.1 ∨ z.2 = x.2) → ¬ (z.1 = y.1 ∨ z.2 = y.2)) →
    (∀ p ∈ U, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∀ l ∈ K, (P.filter (I l)).card = 4 ∧ (U.filter (I l)).card = 1) →
    (K.card : ℝ) ≤ ε * P.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R2.H2 := by
  classical
  intro extract count a ha
  obtain ⟨M, hM⟩ := count (a ^ 2 / 16) (by positivity)
  refine ⟨max M 1, ?_⟩
  intro P L T hsize hTP hc hr hcap hfour hdis ht
  let I := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  obtain ⟨U, hUT, K, hKL, hone, hmass⟩ := extract _ _ T L I (a * P.card)
    (fun l _ => (Finset.card_le_card (Finset.filter_subset_filter _ hTP)).trans (hcap l))
    (fun p hp => (ht p hp).2.2)
  have hk := hM P U K ((le_max_left _ _).trans hsize) (hUT.trans hTP) hc hr hcap
    (fun x hx y hy => hdis x (hUT hx) y (hUT hy))
    (fun p hp => ⟨(ht p (hUT hp)).1, (ht p (hUT hp)).2.1⟩)
    (fun l hl => ⟨hfour l (hKL hl), hone l hl⟩)
  have hn : 0 < P.card := lt_of_lt_of_le (Nat.zero_lt_succ 0) ((le_max_right _ _).trans hsize)
  have hd : 0 < a * (P.card : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hd
  nlinarith [hk, hmass]

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R2_H2_R1
