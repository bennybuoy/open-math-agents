import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1.H2 := by
  intro C hC k
  have hL : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_log_atTop.comp hL
  have hsmall : ∀ᶠ t : ℝ in atTop, C * 6 ^ k * (t ^ k * exp (-t)) < 1 := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (C * 6 ^ k)
    exact h.eventually_lt_const (by simp)
  filter_upwards [ht.eventually hsmall, ht.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_gt_atTop (0 : ℝ))] with N hsmall ht1 hpos
  let t := log (log (N : ℝ))
  change C * 6 ^ k * (t ^ k * exp (-t)) < 1 at hsmall
  change 1 ≤ t at ht1
  have hbound : C * (6 * t) ^ k ≤ log (N : ℝ) := by
    rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_iff₀ (exp_pos t),
      one_mul] at hsmall
    simpa [mul_pow, mul_assoc, t, exp_log hpos] using hsmall.le
  intro q hq
  have hlog : 0 ≤ log (q : ℝ) := by
    cases q with
    | zero => simp
    | succ q => apply log_nonneg; exact_mod_cast Nat.succ_pos q
  have hu : log (q : ℝ) ≤ 4 * t := by
    by_cases hz : q = 0
    · simp [hz]; linarith
    · have h := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hq
      simpa [log_pow, t] using h
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ 2 + log (q : ℝ)) (by linarith : 2 + log (q : ℝ) ≤ 6 * t) k)
    hC.le).trans hbound
