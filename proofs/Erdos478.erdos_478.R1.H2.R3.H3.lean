import OMAReductions.R_Erdos478_erdos_478_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos478_erdos_478_R1_H2_R3.H3 := by
  intro δ hδ
  have hs : HasSum (fun j : ℕ => (-1 : ℝ)^j * (1 / (Nat.factorial j : ℝ)))
      (1 / Real.exp 1) := by
    rw [one_div, ← Real.exp_neg, Real.exp_eq_exp_ℝ]
    simpa only [div_eq_mul_inv, one_mul] using
      NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hs.tendsto_sum_nat δ hδ
  simp only [Real.dist_eq, abs_lt] at hm
  refine ⟨m, ?_, ?_⟩
  · linarith only [(hm (2*m) (by omega)).1]
  · linarith only [(hm (2*m+1) (by omega)).2]
