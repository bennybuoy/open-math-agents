import OMAReductions.R_Erdos891_erdos_891_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos891_erdos_891_R1_H2_R1.H1 := by
  intro M n hM
  have hdiv := Nat.mod_add_div n M
  have hlt := Nat.mod_lt n hM
  by_cases h : n % M = 0
  · exact ⟨0, n / M, hM, by omega⟩
  · refine ⟨M - n % M, n / M + 1, by omega, ?_⟩
    rw [Nat.mul_succ]
    omega
