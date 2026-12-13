import OMAReductions.R_Erdos962_erdos_962_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R2_H2_R1.H1 := by
  intro t ht
  have hp : 0 < t + 1 := by positivity
  have h : Real.exp (-t) ≤ 1 / (t + 1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (Real.add_one_le_exp t)
  have h' : 1 / (t + 1) ≤ t ^ 2 - t + 1 := by
    apply (div_le_iff₀ hp).2
    linarith only [pow_nonneg ht 3]
  linarith only [h.trans h']
