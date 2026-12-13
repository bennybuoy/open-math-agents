import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R3.H1 := by
  intro b
  have h : 3 ^ b % 8 = 1 + 2 * (b % 2) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with he | he
      · rw [he, show (b + 1) % 2 = 1 by omega]
      · rw [he, show (b + 1) % 2 = 0 by omega]
  have hn : 1 + 3 ^ b ≠ 0 := by positivity
  have h₁ := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn
  have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn
  have h₃ := Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hn
  norm_num at h₁ h₂ h₃
  omega
