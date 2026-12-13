import OMAReductions.R_Erdos686_erdos_686_variants_square_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R2.H1 := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.choose_succ_succ (t + 1) 1, Nat.choose_one_right]
    nlinarith only [ih]
