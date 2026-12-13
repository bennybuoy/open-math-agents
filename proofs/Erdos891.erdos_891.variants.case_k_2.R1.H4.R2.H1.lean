import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R2

private lemma transfer (n k a p d : ℕ) (hd : 0 < d)
    (ha : 5 ^ d ≡ 1 [MOD a]) (hp : 5 ^ d ≡ 1 [MOD p])
    (test : ∀ r : Fin d, 5 ^ r.val % a = 1 % a → 5 ^ r.val % p = 1 % p)
    (e : n + 1 = 5 ^ k) (h : a ∣ n) : p ∣ n := by
  have period (m : ℕ) (hm : 5 ^ d ≡ 1 [MOD m]) :
      5 ^ k ≡ 5 ^ (k % d) [MOD m] := by
    have t := (hm.pow (k / d)).mul_left (5 ^ (k % d))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
    exact t
  have start : 5 ^ k ≡ 1 [MOD a] := by
    rw [← e]
    exact (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
  have finish : 5 ^ k ≡ 1 [MOD p] :=
    (period p hp).trans (test ⟨k % d, Nat.mod_lt k hd⟩ ((period a ha).symm.trans start))
  rw [← e] at finish
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 finish)

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R2.H1 := by
  intro x y k hl e
  have avoid (p : ℕ) (hp : p.Prime) (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3) :
      ¬ p ∣ 2 ^ x * 3 ^ y := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact h2 (hp.dvd_of_dvd_pow h)
    · exact h3 (hp.dvd_of_dvd_pow h)
  by_cases hx : 4 ≤ x
  · apply avoid 13 (by norm_num) (by decide) (by decide)
    apply transfer _ k 16 13 4 (by decide) (by decide) (by decide) (by decide) e
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hx) _
  by_cases hy : 2 ≤ y
  · apply avoid 7 (by norm_num) (by decide) (by decide)
    apply transfer _ k 9 7 6 (by decide) (by decide) (by decide) (by decide) e
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 hy) _
  exact (not_le.mpr hl) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show x ≤ 3 by omega))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (show y ≤ 1 by omega)))
