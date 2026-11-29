import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1.H1 := by
  intro p e _ he
  split
  · rename_i h
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    simp only [Nat.factorization_def _ Nat.prime_three]
    simpa using padicValNat.pow_add_pow (p := 3) (x := 1) (y := p)
      (by decide : Odd 3) (by omega) (by decide) h.2
  · rename_i h
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hm : p ^ e % 3 = 2 := by omega
    rw [Nat.pow_mod] at hm
    have hb := Nat.mod_lt p (by decide : 0 < 3)
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0 | h1 | h2
    · simp [h0, zero_pow he.ne'] at hm
    · simp [h1] at hm
    · have hev : Even e := Nat.not_odd_iff_even.mp (fun ho => h ⟨h2, ho⟩)
      obtain ⟨k, hk⟩ := hev
      rw [h2, hk, ← two_mul, pow_mul, Nat.pow_mod (2 ^ 2) k 3] at hm
      norm_num at hm
