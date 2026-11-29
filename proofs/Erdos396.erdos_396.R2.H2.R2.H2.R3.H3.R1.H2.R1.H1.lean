import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n p hp hd
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hd
  have hchoose : 0 < ((n + n).choose n).factorization p := by
    simpa only [Nat.centralBinom, two_mul] using hpos
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hchoose
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hchoose
  obtain ⟨hjRange, hjCarry⟩ := Finset.mem_filter.mp hj
  exact ⟨j, (Finset.mem_Ico.mp hjRange).1, by simpa only [two_mul] using hjCarry⟩
