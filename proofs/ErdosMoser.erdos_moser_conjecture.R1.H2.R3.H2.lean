import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3

open ErdosMoser Finset

private lemma stepSum (k t : ℕ) (ht : 1 ≤ t) :
    powerSum k (t + 1) = powerSum k t + t ^ k := by
  simp only [powerSum, sum_Ico_succ_top ht]

private lemma reflectSum (k n t : ℕ) (he : Even k) (ht : 1 ≤ t)
    (hn : n + 1 = t + t) :
    (powerSum k n : ZMod n) = 2 * (powerSum k t : ZMod n) := by
  unfold powerSum
  push_cast
  rw [← sum_Ico_consecutive _ ht (show t ≤ n by omega), two_mul]
  congr 1
  have h := sum_Ico_reflect (fun i => (i : ZMod n) ^ k) 1
    (m := t) (n := n) (by omega)
  rw [show n + 1 - t = t by omega, Nat.add_sub_cancel] at h
  rw [← h]
  apply sum_congr rfl
  intro i hi
  obtain ⟨_, hi'⟩ := mem_Ico.mp hi
  rw [Nat.cast_sub (by omega : i ≤ n), ZMod.natCast_self, zero_sub, he.neg_pow]

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3.H2 := by
  intro k m hk hm he eq
  have hp := stepSum k (m - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), eq] at hp
  have hs := stepSum k m (by omega)
  rw [eq, ← two_mul] at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    have h := congrArg (Nat.cast : ℕ → ZMod (m - 1)) hp
    have u : (m : ZMod (m - 1)) = 1 := by
      calc
        _ = ((↑(m - 1 : ℕ)) : ZMod (m - 1)) + 1 := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        _ = 1 := by rw [ZMod.natCast_self, zero_add]
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_pow, ZMod.natCast_self,
      zero_pow hk.ne', add_zero, u, one_pow] at h
    exact h.symm.trans Nat.cast_one.symm
  · rw [← ZMod.natCast_eq_natCast_iff, hs, Nat.cast_mul, Nat.cast_pow]
    have h := ZMod.natCast_self (m + 1)
    rw [Nat.cast_add, Nat.cast_one] at h
    rw [eq_neg_of_add_eq_zero_left h, he.neg_pow, one_pow, mul_one]
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      reflectSum k _ m he (by omega) (by omega), eq, Nat.cast_pow, Nat.cast_pow,
      mul_left_comm, ← mul_pow, ← Nat.cast_mul]
    have h : (↑(2 * m : ℕ) : ZMod (2 * m - 1)) = 1 := by
      have u := ZMod.natCast_self (2 * m - 1)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at u
      exact sub_eq_zero.mp u
    rw [h, one_pow, mul_one, Nat.cast_ofNat]
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      reflectSum k _ (m + 1) he (by omega) (by omega), hs, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow, mul_left_comm, mul_left_comm (_ ^ k),
      ← mul_pow, ← Nat.cast_mul]
    have h := ZMod.natCast_self (2 * m + 1)
    rw [Nat.cast_add, Nat.cast_one] at h
    rw [eq_neg_of_add_eq_zero_left h, he.neg_pow, one_pow]
    norm_num
