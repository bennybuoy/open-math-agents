import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2_H2_R2.H3 := by
  intro m hm hp
  exact Nat.minFac_sq_le_self (by omega) hp
