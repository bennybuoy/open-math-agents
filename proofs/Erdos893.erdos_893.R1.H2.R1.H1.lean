import OMAReductions.R_Erdos893_erdos_893_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos893_erdos_893_R1_H2_R1.H1 := by
  intro k hk
  obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℕ) (by omega : k ≠ 0)
  have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  rw [show 2 ^ k + 1 = 2 ^ k - 1 + 2 by omega, Nat.coprime_self_add_right]
  exact Nat.coprime_two_right.mpr ⟨m - 1, by omega⟩
