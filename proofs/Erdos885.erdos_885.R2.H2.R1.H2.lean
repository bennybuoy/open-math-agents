import OMAReductions.R_Erdos885_erdos_885_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos885_erdos_885_R2_H2_R1.H2 := by
  intro n u v h
  have huv : u ≤ v := by nlinarith
  apply Erdos885.mem_factorDifferenceSet_of_eq (b := v - u)
  have hv : v - u + u = v := Nat.sub_add_cancel huv
  rw [← hv] at h
  nlinarith
