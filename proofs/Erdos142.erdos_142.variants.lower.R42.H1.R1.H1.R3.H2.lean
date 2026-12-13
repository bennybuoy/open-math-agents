import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R3.H2
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
