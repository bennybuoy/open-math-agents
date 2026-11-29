import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2

/-! Bound successor incidences by comparing prime exponents in the divisibility hypothesis. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro q e a hq _ S hS hdiv d hd hd2
  have hs0 (p : ℕ) (hp : p ∈ S) : p ≠ 0 := (hS p hp).ne_zero
  have ht0 (r : ℕ) (_ : r ∈ S) : 1 + r ≠ 0 := by omega
  have hprod := Finset.prod_ne_zero_iff.mpr hs0
  have hq0 := hq.ne_zero
  have hval := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr ht0)
    (mul_ne_zero (by positivity) hprod)).mpr hdiv d
  have lower : (S.filter (fun r => d ∣ r + 1)).card ≤
      (∏ r ∈ S, (1 + r)).factorization d := by
    rw [Nat.factorization_prod_apply ht0]
    calc
      _ = ∑ r ∈ S, (if d ∣ r + 1 then 1 else 0) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        split_ifs with h
        · exact (hd.dvd_iff_one_le_factorization (ht0 r hr)).mp (by simpa [add_comm] using h)
        · exact Nat.zero_le _
  have single : (∏ p ∈ S, p).factorization d ≤ 1 := by
    rw [Nat.factorization_prod_apply hs0]
    calc
      _ = ∑ p ∈ S, (if p = d then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(hS p hp).factorization, Finsupp.single_apply]
      _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega
  rw [Nat.factorization_mul (by positivity) hprod, Finsupp.add_apply,
    Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (pow_ne_zero e hq0), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply] at hval
  split_ifs at hval <;> omega
