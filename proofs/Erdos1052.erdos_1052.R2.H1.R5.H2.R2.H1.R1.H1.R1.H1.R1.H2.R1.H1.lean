import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn q hq p hp hodd hd hw
  let e := n.factorization q
  let x := (q : ZMod (p ^ 2)) ^ e
  let y := 1 + x
  obtain ⟨t, ht⟩ := hd
  have hy : y = (p : ZMod (p ^ 2)) * t := by
    change 1 + (q : ZMod (p ^ 2)) ^ n.factorization q = _
    exact_mod_cast congrArg (fun a : ℕ => (a : ZMod (p ^ 2))) ht
  have hpp : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ 2)
  have hpy : (p : ZMod (p ^ 2)) * y = 0 := by
    rw [hy, ← mul_assoc, ← sq, hpp, zero_mul]
  have hyy : y * y = 0 := by
    nth_rw 1 [hy]
    rw [mul_right_comm, hpy, zero_mul]
  have hpow (k : ℕ) : (1 - y) ^ k = 1 - k * y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (1 - y) k, ih, Nat.cast_succ]
      linear_combination (k : ZMod (p ^ 2)) * hyy
  have hx : x ^ (p - 1) = 1 := by
    change ((q : ZMod (p ^ 2)) ^ e) ^ _ = _
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw, one_pow]
  have heven : Even (p - 1) := hp.even_sub_one hodd
  have hminus : 1 - y = -x := by dsimp [y]; ring
  have hz := hpow (p - 1)
  rw [hminus, heven.neg_pow, hx, Nat.cast_sub hp.one_le, Nat.cast_one] at hz
  have hy0 : y = 0 := by linear_combination hpy - hz
  have hs : p ^ 2 ∣ 1 + q ^ n.factorization q := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hy0
  have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2_H1_R5.balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hq
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
  exact (hc.pow_left 2).dvd_of_dvd_mul_left (hs.trans hprod)
