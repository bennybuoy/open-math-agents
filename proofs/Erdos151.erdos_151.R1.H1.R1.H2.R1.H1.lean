import OMAReductions.R_Erdos151_erdos_151_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R1_H2_R1.H1 := by
  intro n I D
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp
