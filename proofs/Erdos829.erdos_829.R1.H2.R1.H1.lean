import OMAReductions.R_Erdos829_erdos_829_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos829_erdos_829_R1_H2_R1.H1 := by
  intro a b c d hs hc ho
  by_cases hz : a + b = 0
  · omega
  have hp : a * b = c * d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 * (a + b) by omega)
    calc
      _ = (a + b) ^ 3 - (a ^ 3 + b ^ 3) := by
        exact Nat.eq_sub_of_add_eq (by ring)
      _ = (c + d) ^ 3 - (c ^ 3 + d ^ 3) := by rw [hs, hc]
      _ = _ := by
        rw [hs]
        exact (Nat.eq_sub_of_add_eq (by ring)).symm
  have he : (a : ℤ) + b = c + d := by exact_mod_cast hs
  have hm : (a : ℤ) * b = c * d := by exact_mod_cast hp
  have hf : ((a : ℤ) - c) * (a - d) = 0 := by
    linear_combination (a : ℤ) * he - hm
  rcases mul_eq_zero.mp hf with h | h <;> omega
