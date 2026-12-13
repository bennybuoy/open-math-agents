import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R2.H1 := by
  intro k j _
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, _, rfl⟩
  exact (Finset.card_le_card hS).trans_eq (Nat.card_Icc _ _)
