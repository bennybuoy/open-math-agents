import OMAReductions.R_Erdos410_erdos_410_R1_H2_R2

open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R1_H2_R2.H1 := by
  intro A
  obtain ⟨r, hr⟩ := exists_nat_gt (Real.exp (A : ℝ))
  have ha : (A : ℝ) ≤ harmonic r := by
    apply le_trans _ (log_add_one_le_harmonic r)
    rw [← Real.log_exp (A : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (hr.le.trans (by norm_cast; omega))
  refine ⟨r, fun x hx => ?_⟩
  by_cases hzero : x = 0
  · simp [hzero]
  have hd (i : ℕ) (hi : i ∈ Finset.Icc 1 r) : i ∣ x :=
    (Nat.dvd_factorial (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).trans hx
  rw [sigma_one_apply, ← Nat.sum_div_divisors]
  apply le_trans _ (Finset.sum_le_sum_of_subset
    (show Finset.Icc 1 r ⊆ x.divisors from fun i hi => Nat.mem_divisors.mpr ⟨hd i hi, hzero⟩))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg x)).trans
  rw [mul_comm]
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv, Nat.cast_div (hd i hi)
    (by exact_mod_cast (show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega))]
