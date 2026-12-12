import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1

/-!
The cubic bound on `1 + log W` gives `W ≤ (3/2)^n`. The remaining factor
`(4/3)^n` in `2^n` eventually dominates `4 * n^8`, enough to cover the ceiling
and the factor of two lost in passing to `2^(n-1)`.
-/

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1.H2 := by
  have hsmall := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 8
    (show (1 : ℝ) < 4 / 3 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hsmall.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨N + 6, ?_⟩
  intro n W L hn hw hc hL
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
  have hw1 : (1 : ℝ) ≤ W := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < W := by positivity
  have hlog : 3 * Real.log W ≤ (n : ℝ) := by
    have h := Real.log_nonneg hw1
    linarith only [hc, sq_nonneg (Real.log W), pow_nonneg h 3]
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hbase : W + 1 ≤ 2 ^ n := by
    have h : (W : ℝ) + 1 ≤ 2 ^ n := by
      calc
        _ ≤ 2 * (W : ℝ) := by linarith
        _ ≤ 2 ^ n := by
          apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
          rw [Real.log_mul (by norm_num) hw0.ne', Real.log_pow]
          have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
            rw [show (1 : ℝ) / 2 = 1 - (2 : ℝ)⁻¹ by norm_num]
            exact Real.one_sub_inv_le_log_of_pos (by norm_num)
          linarith only [hn6, hlog, htwo, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast h
  have hsize : L ≤ 2 ^ (n ^ 2) := by
    rw [sq, pow_mul]
    exact hL.trans (Nat.pow_le_pow_left hbase n)
  refine ⟨hsize, ?_⟩
  have hlogL : Real.log L ≤ (n : ℝ) ^ 2 := by
    by_cases h : L = 0
    · simp [h]
    have hle := Real.log_le_log (show (0 : ℝ) < L by positivity)
      (show (L : ℝ) ≤ 2 ^ (n ^ 2) by exact_mod_cast hsize)
    rw [Real.log_pow, Nat.cast_pow] at hle
    exact hle.trans (mul_le_of_le_one_right (sq_nonneg _) htwo)
  have hceil : ⌈(W : ℝ) * (1 + Real.log L)⌉₊ ≤ W * (1 + n ^ 2) := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add_right hlogL _) hw0.le
  have hW : (W : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
    apply (Real.log_le_log_iff hw0 (by positivity)).mp
    rw [Real.log_pow]
    have hthird : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      norm_num at h
      exact h
    linarith only [hlog, mul_le_mul_of_nonneg_left hthird (Nat.cast_nonneg (α := ℝ) n)]
  have hpoly : 4 * (n : ℝ) ^ 8 ≤ (4 / 3 : ℝ) ^ n := by
    have h := hN n (by omega)
    change ‖(n : ℝ) ^ 8‖ ≤ 1 / 4 * ‖(4 / 3 : ℝ) ^ n‖ at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
    linarith only [h]
  apply (Nat.mul_le_mul_left (n ^ 6) hceil).trans
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) by decide)
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
  suffices 2 * ((n : ℝ) ^ 6 * (W * (1 + (n : ℝ) ^ 2))) ≤ 2 ^ n by exact_mod_cast this
  calc
    _ ≤ 2 * ((n : ℝ) ^ 6 * (W * (2 * (n : ℝ) ^ 2))) := by
      have h : 1 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith only [hn6]
      gcongr
    _ = 4 * (n : ℝ) ^ 8 * W := by ring
    _ ≤ (4 / 3 : ℝ) ^ n * (3 / 2 : ℝ) ^ n := by gcongr
    _ = 2 ^ n := by rw [← mul_pow]; norm_num
