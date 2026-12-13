import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R1_H2_R1.H1 := by
  intro s w g x d hd hgap
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rcases hgap i hi with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),
        max_eq_right (show g i - (x + 2*d) ≤ 0 by linarith),
        max_eq_right (show g i - (x + d) ≤ 0 by linarith)]
    simp
  · rw [max_eq_left (show 0 ≤ g i - x by linarith),
        max_eq_left (sub_nonneg.mpr h),
        max_eq_left (show 0 ≤ g i - (x + d) by linarith)]
    ring
