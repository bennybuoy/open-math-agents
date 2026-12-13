import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R2

open Filter Real

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R2.H1 := by
  have ht : Tendsto (fun m : ℕ => ((5 * m : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by change m ≤ 5 * m; omega) tendsto_id
  apply eventually_atTop.1
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (40 * (log 4 + 1)))] with m hp hl
  rw [← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]
  dsimp only [Function.comp_apply] at hp hl
  rw [Nat.floor_natCast] at hp
  have hpos : 0 < log (↑(5 * m : ℕ) : ℝ) :=
    lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith) hl
  have hb := (le_div_iff₀ hpos).mp hp
  push_cast at hb hl hpos
  have h : 8 * (Nat.primeCounting (5 * m) : ℝ) ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m)]
  exact_mod_cast h
