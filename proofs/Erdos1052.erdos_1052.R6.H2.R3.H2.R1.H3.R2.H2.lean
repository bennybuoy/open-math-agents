import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2.H2 := by
  intro n hn
  rw [Nat.factorization_def n Nat.prime_two]
  exact (OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_two_structure hn).2.2
