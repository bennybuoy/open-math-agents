import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2

/-! Four successive selections cover the fibers on a positive fraction of labels. -/
open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H2 := by
  classical
  intro α G S hered four select
  have capture (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
        ∀ (V : Finset ℝ²) (A : Finset α), N ≤ V.card → G V A →
        ε * (V.card : ℝ) ^ 2 ≤ A.card →
        ∀ f : ℕ → α → ℝ², (∀ i < k, ∀ a ∈ A, f i a ∈ S V a) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, c * A.card ≤ (B.card : ℝ) ∧
            ∀ a ∈ B, ∀ i < k, eval (fun j => f i a j) F = 0 := by
    induction k generalizing ε with
    | zero =>
      refine ⟨0, 1, one_pos, 0, ?_⟩
      intro V A _ _ _ f _
      exact ⟨1, one_ne_zero, by simp, A, Finset.Subset.rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨d, c, hc, N, first⟩ := ih ε hε
      obtain ⟨e, b, hb, M, last⟩ := select (c * ε) (mul_pos hc hε)
      refine ⟨d + e, b * c, mul_pos hb hc, max N M, ?_⟩
      intro V A hN hG hd f hf
      obtain ⟨F, hF, hdeg, B, hBA, hmass, hz⟩ :=
        first V A (le_trans (le_max_left _ _) hN) hG hd f
          (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      obtain ⟨P, hP, hpdeg, hpmas⟩ := last V B (le_trans (le_max_right _ _) hN)
        (hered V A B hG hBA)
        (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hd hc.le).trans hmass)
        (f k) (fun a ha => hf k (Nat.lt_succ_self _) a (hBA ha))
      refine ⟨F * P, mul_ne_zero hF hP, (MvPolynomial.totalDegree_mul F P).trans (Nat.add_le_add hdeg hpdeg),
        B.filter (fun a => eval (fun j => f k a j) P = 0), (Finset.filter_subset _ _).trans hBA, ?_, ?_⟩
      · rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hmass hb.le).trans hpmas
      · intro a ha i hi
        obtain ⟨haB, haP⟩ := Finset.mem_filter.mp ha
        rw [map_mul]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · rw [hz a haB i h, zero_mul]
        · rw [haP, mul_zero]
  intro ε hε
  obtain ⟨d, c, hc, N, run⟩ := capture 4 ε hε
  refine ⟨d, c, hc, N, ?_⟩
  intro V A hN hG hd
  let enum (a : α) (ha : a ∈ A) : ↥(S V a) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by simpa using four V A hG a ha)
  let f (i : ℕ) (a : α) : ℝ² :=
    if h : a ∈ A ∧ i < 4 then ((enum a h.1).symm ⟨i, h.2⟩).val else 0
  obtain ⟨F, hF, hdeg, B, hBA, hmass, hz⟩ := run V A hN hG hd f (by
    intro i hi a ha
    simp only [f, dif_pos (And.intro ha hi)]
    exact Subtype.property _)
  refine ⟨F, hF, hdeg, hmass.trans ?_⟩
  exact_mod_cast Finset.card_le_card (show B ⊆ A.filter _ from by
    intro a ha
    refine Finset.mem_filter.mpr ⟨hBA ha, ?_⟩
    intro p hp
    let i := enum a (hBA ha) ⟨p, hp⟩
    have h := hz a ha i.val i.isLt
    simpa [f, hBA ha, i.isLt, i] using h)
