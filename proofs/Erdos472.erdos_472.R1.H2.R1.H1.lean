import OMAReductions.R_Erdos472_erdos_472_R1_H2_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos472_erdos_472_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos472_erdos_472_R1_H2_R1.H1
  intro x hx
  exact (by decide : ∀ n : Fin 201, n.val.Prime →
    ∃ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ),
      (n.val + p - 1).Prime) ⟨x, Nat.lt_succ_of_le hx⟩
