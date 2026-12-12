import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2_H1_R1.H3 := by
  intro X N n t hX _ht h
  have upper : (N.choose n : ℝ) ≤ (N : ℝ)^n := by
    exact_mod_cast Nat.choose_le_pow N n
  have lower := Nat.pow_sub_le_descFactorial N t
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at lower
  have pos : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper hX) ?_
  apply (mul_lt_mul_iff_left₀ pos).mp
  exact h.trans_le (by exact_mod_cast lower)
