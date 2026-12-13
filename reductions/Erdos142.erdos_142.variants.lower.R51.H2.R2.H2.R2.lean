import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2

/-! Iterate a density increment on symmetric subsets of affine progressions.
The sixth logarithmic moment absorbs the loss of scale at every step. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R2

open Filter Real

/-- Pulling back along an increasing affine map preserves progression-freeness. -/
def H1 : Prop :=
  ∀ (k a d : ℕ) (B C : Finset ℕ), 0 < d →
    (∀ x ∈ C, a + d * x ∈ B) →
    (B : Set ℕ).IsAPOfLengthFree k → (C : Set ℕ).IsAPOfLengthFree k

/-- Above the inverse sixth power threshold, find a shorter progression
carrying a symmetric set of indices of at least twice the original density.
Only a tenth of the logarithmic length may be lost. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N →
      (∃ s : ℕ, ∀ x ∈ B, ∃ y ∈ B, x + y = s) →
      (B : Set ℕ).IsAPOfLengthFree k →
      (N : ℝ) < B.card * log (N : ℝ) ^ 6 →
      ∃ (M a d : ℕ) (C : Finset ℕ), 0 < M ∧ M < N ∧ 0 < d ∧
        9 * log (N : ℝ) ≤ 10 * log (M : ℝ) ∧
        C ⊆ Finset.Icc 1 M ∧ (∀ x ∈ C, a + d * x ∈ B) ∧
        (∃ t : ℕ, ∀ x ∈ C, ∃ y ∈ C, x + y = t) ∧
        2 * (B.card : ℝ) * M ≤ C.card * (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2.H2 := by
  intro hp hi k hk hr
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hi k hk hr)
  let K : ℝ := 1 + (L : ℝ) ^ 6
  have hK : 1 ≤ K := by unfold K; simp
  have bound (N : ℕ) (hn : 0 < N) (B : Finset ℕ) (hb : B ⊆ Finset.Icc 1 N)
      (hs : ∃ s : ℕ, ∀ x ∈ B, ∃ y ∈ B, x + y = s)
      (hf : (B : Set ℕ).IsAPOfLengthFree k) :
      (B.card : ℝ) * log (N : ℝ) ^ 6 ≤ K * N := by
    induction N using Nat.strong_induction_on generalizing B with
    | h N ih =>
      have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
      have hl := log_nonneg hn'
      by_cases h : L ≤ N
      · by_cases hd : (N : ℝ) < B.card * log (N : ℝ) ^ 6
        · obtain ⟨M, a, d, C, hm, hmn, hd', hscale, hc, he, ht, hg⟩ :=
            hL N h B hb hs hf hd
          have recB := ih M hmn hm C hc ht (hp k a d B C hd' he hf)
          have hpow : log (N : ℝ) ^ 6 ≤ 2 * log (M : ℝ) ^ 6 := by
            have h := pow_le_pow_left₀ (by positivity : 0 ≤ 9 * log (N : ℝ)) hscale 6
            linarith [show 0 ≤ log (M : ℝ) ^ 6 by positivity]
          apply le_of_mul_le_mul_right _ (by positivity : 0 < (M : ℝ))
          calc
            _ ≤ (B.card : ℝ) * (2 * log (M : ℝ) ^ 6) * M := by gcongr
            _ = (2 * (B.card : ℝ) * M) * log (M : ℝ) ^ 6 := by ring
            _ ≤ (C.card * (N : ℝ)) * log (M : ℝ) ^ 6 := by gcongr
            _ = (C.card * log (M : ℝ) ^ 6) * N := by ring
            _ ≤ (K * M) * N := by gcongr
            _ = _ := by ring
        · exact (le_of_not_gt hd).trans (le_mul_of_one_le_left (by positivity) hK)
      · have hc : B.card ≤ N := by simpa using Finset.card_le_card hb
        have hlog : log (N : ℝ) ≤ L :=
          (log_le_self (by positivity)).trans (by exact_mod_cast (le_of_not_ge h))
        rw [mul_comm K]
        exact mul_le_mul (Nat.cast_le.mpr hc)
          ((pow_le_pow_left₀ hl hlog 6).trans (by unfold K; linarith))
          (by positivity) (by positivity)
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop K, eventually_gt_atTop (0 : ℕ)] with N hg hn
  change K ≤ log (N : ℝ) at hg
  intro B hb hs hf
  have hpos : 0 ≤ log (N : ℝ) := by linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < K)
  calc
    _ ≤ (B.card : ℝ) * log (N : ℝ) ^ 5 * log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (B.card : ℝ) * log (N : ℝ) ^ 6 := by ring
    _ ≤ K * N := bound N hn B hb hs hf
    _ = _ := mul_comm _ _

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R2
