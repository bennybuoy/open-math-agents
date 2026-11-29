import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2

/-! The product of primes of order d divides the corresponding Mersenne number. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2.H2 := by
  intro d _ s hs
  apply Finset.prod_primes_dvd _ (fun p hp => (hs p hp).1.prime)
  intro p hp
  have hpow : (2 : ZMod p) ^ d = 1 := (hs p hp).2 ▸ pow_orderOf_eq_one _
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < 2 ^ d)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, hpow, sub_self]
