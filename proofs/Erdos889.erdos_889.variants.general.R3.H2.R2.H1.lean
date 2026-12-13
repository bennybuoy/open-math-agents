import OMAReductions.R_Erdos889_erdos_889_variants_general_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R2.H1 := by
  intro n i k p hik _ hpi hpk
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt hik)
  simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hpk hpi
