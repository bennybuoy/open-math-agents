import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1.H2 := by
  intro L D hL sq hD fac
  letI : NeZero L := ⟨hL.ne'⟩
  have hd : carmichael L ∣ D := by
    rw [carmichael_factorization]
    apply Finset.lcm_dvd
    intro q hq
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    rw [Nat.factorization_eq_one_of_squarefree sq hp hdiv, pow_one]
    apply (carmichael_dvd_totient q).trans
    rw [Nat.totient_prime hp]
    exact fac q hp hdiv
  rw [← carmichael_eq_exponent hL.ne', ← Fintype.card_eq_nat_card,
    ZMod.card_units_eq_totient]
  have hc : 0 < carmichael L := Nat.pos_of_dvd_of_pos hd hD
  have hc1 : (1 : ℝ) ≤ carmichael L := by exact_mod_cast hc
  have ht : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.mpr hL
  have bound : (L.totient : ℝ) / carmichael L ≤ L :=
    (div_le_self ht.le hc1).trans (by exact_mod_cast Nat.totient_le L)
  have logL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.log_le_log (by positivity) bound) 1) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hD hd) (by positivity)
