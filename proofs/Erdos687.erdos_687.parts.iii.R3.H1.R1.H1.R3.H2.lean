import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R3

open Filter

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R3.H2 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + (n : ℝ) ^ (5 / 8 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by positivity))
      tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [ht.eventually hl, eventually_ge_atTop 1] with n hn hn1
  let h := (n : ℝ) ^ (5 / 8 : ℝ)
  let x := (n : ℝ) + h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp : 0 < h := by unfold h; positivity
  have hx : 0 < x := by unfold x; positivity
  have hle : h ≤ n := Real.rpow_le_self_of_one_le hn' (by norm_num)
  have hb : x ^ (5 / 8 : ℝ) ≤ 2 * h := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ (5 / 8 : ℝ) :=
        Real.rpow_le_rpow hx.le (by unfold x; linarith) (by norm_num)
      _ ≤ 2 * h := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hp.le
  change ‖Real.log x‖ ≤ 1 / 16 * ‖x ^ (1 / 8 : ℝ)‖ at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < x ^ (1 / 8 : ℝ))] at hn
  change 2 * Real.sqrt x * Real.log x < h / 2
  calc
    _ ≤ 2 * Real.sqrt x * (1 / 16 * x ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (by positivity)
    _ = x ^ (5 / 8 : ℝ) / 8 := by
      rw [Real.sqrt_eq_rpow, show (5 / 8 : ℝ) = 1 / 2 + 1 / 8 by norm_num,
        Real.rpow_add hx]
      ring
    _ < h / 2 := by linarith
