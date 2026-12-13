import OMAReductions.R_Erdos458_erdos_458_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R2_H2_R1.H1 := by
  intro i
  obtain ⟨r, hr, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime i).ne_zero
  refine le_trans ?_ hle
  exact le_of_not_gt fun h => hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hr)
