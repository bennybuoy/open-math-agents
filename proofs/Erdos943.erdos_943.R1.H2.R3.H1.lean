import OMAReductions.R_Erdos943_erdos_943_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1_H2_R3.H1 := by
  intro x hx
  by_cases hz : x = 0
  · exact ⟨1, 0, squarefree_one, fun _ => rfl, by simp [hz]⟩
  obtain ⟨b, t, hb, ht, e, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hz)
  have hbt : b ∣ t := by
    apply (Nat.factorization_le_iff_dvd hb.ne' ht.ne').mp
    intro p
    by_cases hp : b.factorization p = 0
    · simp [hp]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors
      (show p ∈ b.factorization.support from Finsupp.mem_support_iff.mpr hp)
    have hd : p ∣ x := e ▸ dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos hp) _
    have htwo := (hprime.pow_dvd_iff_le_factorization hz).mp (hx p hprime hd)
    rw [← e, Nat.factorization_mul (pow_ne_zero _ ht.ne') hb.ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at htwo
    have hone := hsf.natFactorization_le_one p
    omega
  obtain ⟨u, rfl⟩ := hbt
  refine ⟨b, u, hsf, ?_, ?_⟩
  · intro hu
    simp [hu] at ht
  · rw [← e]
    ring
