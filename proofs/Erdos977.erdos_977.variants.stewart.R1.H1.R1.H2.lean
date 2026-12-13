import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1

open Real

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1.H2 := by
  obtain ⟨C, hC⟩ := exists_nat_gt (exp 8)
  refine ⟨C, ?_⟩
  intro p n hp hn
  dsimp only
  set s := p * exp (-log p / (51.9 * log (log p)))
  have hpe := hC.trans hp
  have hp0 := (exp_pos 8).trans hpe
  have hl : 8 < log p := by
    simpa using log_lt_log (exp_pos 8) hpe
  have hl0 : 0 < log p := by linarith
  have h2 : 1 / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr (show (0 : ℝ) < 2 by norm_num))
    rw [log_inv] at h
    linarith
  have h2p : 0 < log 2 := by linarith
  have hd : 1 ≤ 51.9 * log (log p) := by
    have := log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ log p by linarith)
    linarith
  have hs : 1 ≤ s := by
    have he : -log p ≤ -log p / (51.9 * log (log p)) := by
      apply (le_div_iff₀ (by linarith : 0 < 51.9 * log (log p))).mpr
      nlinarith
    calc
      1 = p * exp (-log p) := by rw [exp_neg, exp_log hp0, mul_inv_cancel₀ hp0.ne']
      _ ≤ s := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hp0.le
  have hs0 : 0 < s := by linarith
  have hnl := log_le_log (show (0 : ℝ) < 2 by norm_num) hn
  have hcoef : 4 < log 2 * log p := by nlinarith
  rcases le_or_gt n (2 * s) with h | h
  · apply lt_of_le_of_lt (min_le_left _ _)
    apply (div_lt_iff₀ hl0).mpr
    have hb : 2 < log n * log p := by nlinarith
    calc
      n * log 2 ≤ 2 * s * log 2 := by gcongr
      _ < s * log 2 * log n * log p := by
        nlinarith only [mul_lt_mul_of_pos_left hb (mul_pos hs0 h2p)]
  · apply lt_of_le_of_lt (min_le_right _ _)
    have hg := log_lt_log (by positivity : 0 < 2 * s) h
    rw [log_mul (by norm_num) hs0.ne'] at hg
    set d := log n - log s
    have hd2 : 1 / 2 < d := by unfold d; linarith
    have hsize := log_le_sub_one_of_pos hs0
    have hb : log n < 3 * s * d := by
      have hsd : d ≤ s * d := by nlinarith
      have he : log n = d + log s := by unfold d; ring
      nlinarith
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hl0]
    calc
      log n < 3 * s * d := hb
      _ < (s * log 2 * log n - s * log 2 * log s) * log p := by
        have ht := mul_lt_mul_of_pos_left hcoef (mul_pos hs0 (show 0 < d by linarith))
        have ht' : 0 < s * d := mul_pos hs0 (by linarith)
        unfold d at *
        nlinarith only [ht, ht']
