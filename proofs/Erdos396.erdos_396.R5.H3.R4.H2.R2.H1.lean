import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R2.H1 := by
  intro n p r hp hr hcarry
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  let b := Nat.log p (n + n) + r + 1
  have hb : Nat.log p (n + n) < b := by unfold b; omega
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hr, by unfold b; omega⟩, by rwa [two_mul] at hcarry⟩⟩
