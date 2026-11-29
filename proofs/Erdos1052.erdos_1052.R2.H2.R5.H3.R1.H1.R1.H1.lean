import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1.H1 := by
  intro a c _ he hc p hp hM hd
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h20 : (2 : ℕ) ^ a ≠ 0 := by positivity
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  rw [Nat.factorization_mul h20 hc0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow] at hdiv
  by_cases h : q = 2
  · subst q
    rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat,
      Nat.add_zero] at hdiv
    have hpow := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hM, mul_one] at hpow
    change 2 ^ (1 + p).factorization 2 = 1 + p at hpow
    have h4 : p % 4 = 3 := by
      have hp2 := hp.two_le
      generalize (1 + p).factorization 2 = e at hpow
      rcases e with _ | ⟨_|e⟩
      · simp at hpow; omega
      · simp at hpow; omega
      · simp only [pow_succ] at hpow
        omega
    obtain ⟨k, rfl⟩ := he
    let _ : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    rw [pow_add, ← sq] at hz
    have hs : ((2 : ZMod p) ^ k) ^ 2 = -1 := by linear_combination hz
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hs h4).elim
  · rw [Finsupp.single_eq_of_ne h, zero_add] at hdiv
    apply (hp.prime.dvd_finsetProd_iff _).mpr
    refine ⟨q, Nat.mem_primeFactors.mpr ⟨hqprime, ?_, hc0⟩, hdiv⟩
    exact (hqprime.dvd_mul.mp hqd).resolve_left fun hd2 =>
      h ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp (hqprime.dvd_of_dvd_pow hd2))
