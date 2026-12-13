import OMAReductions.R_Erdos5_erdos_5_variants_dense_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R2_H2_R1.H1 := by
  intro W P
  simpa only [smul_eq_mul, sq] using
    Finset.sum_comp (s := P) (fun r => (P.filter fun q => q % W = r).card)
      (fun p => p % W)
