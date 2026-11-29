import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H1 := by
  intro p q e hp hodd horder hdouble
  by_cases hd : p ∣ orderOf (q : ZMod (p ^ 2))
  · left
    have htwo : ¬ p ∣ 2 := fun h =>
      hodd (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
    exact (hp.dvd_mul.mp (hd.trans hdouble)).resolve_left htwo
  · right
    obtain ⟨u, hu⟩ := (orderOf_ne_zero_iff.mp horder).isUnit
    have hpow := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) (ZMod.pow_totient u)
    simp only [Units.val_pow_eq_pow_val, Units.val_one, hu,
      Nat.totient_prime_pow_succ hp 1, pow_one] at hpow
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left
    exact orderOf_dvd_of_pow_eq_one hpow
