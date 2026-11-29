import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2

/-! Bounded prime divisors give a uniform exponent bound by multiplicative orders. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2.H2 := by
  intro B
  refine ⟨2 ^ B.factorial, ?_⟩
  intro a hc hs
  rcases a with _ | t
  · exact Nat.zero_le _
  let a := t + 1
  change a ≤ _
  change Nat.Coprime a (2 ^ a + 1) at hc
  have hd : 2 ^ a + 1 ∣ 2 ^ B.factorial - 1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k =>
      have hpn : p ∣ 2 ^ a + 1 := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hk
      have h2n : Nat.Coprime 2 (2 ^ a + 1) := by
        simp [a, pow_succ, Nat.coprime_comm, Nat.coprime_two_right]
      have h2p := h2n.coprime_dvd_right hpn
      let m := p ^ (k + 1)
      let x : ZMod m := 2
      have hx : x ^ a + 1 = 0 := by
        simpa [x] using (ZMod.natCast_eq_zero_iff _ m).2 hk
      have hxa : x ^ a = -1 := eq_neg_of_add_eq_zero_left hx
      have ho : orderOf x ∣ a * 2 := by
        apply orderOf_dvd_of_pow_eq_one
        simp [pow_mul, hxa]
      have hφ := Nat.ModEq.pow_totient (h2p.pow_right (k + 1))
      have he : x ^ m.totient = 1 := by
        simpa [x, m] using (ZMod.natCast_eq_natCast_iff _ _ m).2 hφ
      have hoe := orderOf_dvd_of_pow_eq_one he
      change orderOf x ∣ (p ^ (k + 1)).totient at hoe
      rw [Nat.totient_prime_pow_succ hp] at hoe
      have hcop : Nat.Coprime (orderOf x) (p ^ k) :=
        ((hc.coprime_dvd_right hpn).mul_left h2p).coprime_dvd_left ho |>.pow_right k
      have hsmall := hcop.dvd_of_dvd_mul_left hoe
      have hfac : p - 1 ∣ B.factorial := Nat.dvd_factorial (by have := hp.two_le; omega)
        ((Nat.sub_le _ _).trans (hs p hp hpn))
      have heq := orderOf_dvd_iff_pow_eq_one.mp (hsmall.trans hfac)
      apply (ZMod.natCast_eq_zero_iff _ m).1
      rw [Nat.cast_sub (Nat.two_pow_pos B.factorial : 1 ≤ 2 ^ B.factorial)]
      simpa [x] using sub_eq_zero.mpr heq
  have hpos : 1 < (2 : ℕ) ^ B.factorial := one_lt_pow₀ (by decide) (Nat.factorial_pos _).ne'
  have := Nat.le_of_dvd (by omega : 0 < 2 ^ B.factorial - 1) hd
  have := Nat.lt_two_pow_self (n := a)
  omega
