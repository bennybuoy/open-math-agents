import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R2

open Filter Real

/-- Fixed positive density case of qualitative Szemerédi, applied to the union. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), (
      (∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) ∧
      (F : Set (Finset ℕ)).PairwiseDisjoint id ∧ F.biUnion id ⊆ Finset.Icc 1 N ∧
      (F.biUnion id : Set ℕ).IsAPOfLengthFree k) → ((F.card : ℝ) / N) ≤ 1 / 32

/-- In the sparse range, find a denser packing on a scale at least √N.
The new packing need not use the same triples. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), (
      (∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) ∧
      (F : Set (Finset ℕ)).PairwiseDisjoint id ∧ F.biUnion id ⊆ Finset.Icc 1 N ∧
      (F.biUnion id : Set ℕ).IsAPOfLengthFree k) → ((F.card : ℝ) / N) ≤ 1 / 32 →
      1 < ((F.card : ℝ) / N) * log (N : ℝ) ^ 4 →
      ∃ M : ℕ, M < N ∧ log (N : ℝ) ≤ 2 * log (M : ℝ) ∧
        ∃ G : Finset (Finset ℕ), (
      (∀ T ∈ G, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) ∧
      (G : Set (Finset ℕ)).PairwiseDisjoint id ∧ G.biUnion id ⊆ Finset.Icc 1 M ∧
      (G.biUnion id : Set ℕ).IsAPOfLengthFree k) ∧ 16 * ((F.card : ℝ) / N) ≤ ((G.card : ℝ) / M)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1.H2 := by
  intro cap step k hk hr
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (((cap k hk hr).and (step k hk hr)).and (ht.eventually_ge_atTop 1))
  let C := (2 * log (B : ℝ)) ^ 4
  have hb : 1 ≤ log (B : ℝ) := (hB B le_rfl).2
  have hc : 1 ≤ C := one_le_pow₀ (by linarith : 1 ≤ 2 * log (B : ℝ))
  have bound (N : ℕ) (hn : B ≤ N) (F : Finset (Finset ℕ)) (hf : (
      (∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) ∧
      (F : Set (Finset ℕ)).PairwiseDisjoint id ∧ F.biUnion id ⊆ Finset.Icc 1 N ∧
      (F.biUnion id : Set ℕ).IsAPOfLengthFree k)) :
      ((F.card : ℝ) / N) * log (N : ℝ) ^ 4 ≤ C := by
    induction N using Nat.strong_induction_on generalizing F with
    | h N ih =>
      obtain ⟨⟨small, inc⟩, hl⟩ := hB N hn
      have hs := small F hf
      by_cases base : log (N : ℝ) ≤ 2 * log (B : ℝ)
      · exact (mul_le_of_le_one_left (by positivity) (by linarith : ((F.card : ℝ) / N) ≤ 1)).trans
          (pow_le_pow_left₀ (by linarith) base 4)
      by_contra! bad
      obtain ⟨M, hm, hscale, G, hg, hd⟩ := inc F hf hs (hc.trans_lt bad)
      have hmB : B ≤ M := by
        by_contra! lt
        have mp : 0 < (M : ℝ) := by
          by_contra! hz
          have he : (M : ℝ) = 0 := le_antisymm hz (by positivity)
          rw [he, log_zero] at hscale
          linarith
        have := Real.log_le_log mp (show (M : ℝ) ≤ B by exact_mod_cast lt.le)
        linarith
      have dn : 0 ≤ ((F.card : ℝ) / N) := by positivity
      apply bad.not_ge
      calc
        _ ≤ ((F.card : ℝ) / N) * (2 * log (M : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hscale 4) dn
        _ = 16 * ((F.card : ℝ) / N) * log (M : ℝ) ^ 4 := by ring
        _ ≤ ((G.card : ℝ) / M) * log (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hd (by positivity)
        _ ≤ C := ih M hm hmB G hg
  filter_upwards [eventually_ge_atTop B, ht.eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℕ)] with N hn hl hp
  intro F ht' hd hi ha
  have h := bound N hn F ⟨ht', hd, hi, ha⟩
  have lp : 0 < log (N : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hc.trans hl)
  have np : 0 < (N : ℝ) := by exact_mod_cast hp
  apply (le_div_iff₀ (by positivity : 0 < log (N : ℝ) ^ 3)).2
  apply le_of_mul_le_mul_right _ lp
  rw [div_mul_eq_mul_div] at h
  convert (div_le_iff₀ np).1 (h.trans hl) using 1 <;> ring

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R2
