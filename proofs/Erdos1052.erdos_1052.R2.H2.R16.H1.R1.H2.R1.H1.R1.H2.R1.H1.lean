import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasLehmer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro c a hc ha
  dsimp only
  intro p hp ⟨k, hk⟩ hd
  by_cases h3 : p = 3
  · simp [h3]
  apply Finset.mem_insert_of_mem
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc2 : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have fac := Nat.factorization_mul (pow_ne_zero a (by decide : 2 ≠ 0)) hc0
  by_cases he : q = 2
  · subst q
    rw [fac, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hc2, add_zero] at hdq
    have hm : mersenne k = p := by unfold mersenne; omega
    have hkp : k.Prime := Nat.Prime.of_mersenne (hm ▸ hp)
    have ko := hkp.odd_of_ne_two (by rintro rfl; norm_num at hk; omega)
    have hpow : (2 : ZMod p)^k = 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) hk
      push_cast at h
      simpa using h.symm
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdq
    push_cast at hz
    have hneg : (2 : ZMod p)^a = -1 := by linear_combination hz
    have hh : ((2 : ZMod p)^a)^k = ((2 : ZMod p)^k)^a := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hneg, ko.neg_one_pow, hpow, one_pow] at hh
    have hz2 : (2 : ZMod p) = 0 := by linear_combination -hh
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz2)
    have := Nat.le_of_dvd (by decide : 0 < 2) hp2
    have := hp.two_le
    have hpe : p = 2 := by omega
    subst p
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hkp.two_le
    omega
  · have hqp := Nat.prime_of_mem_primeFactors hq
    have hn : ¬ q ∣ 2^a := fun h => he ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp
      (hqp.dvd_of_dvd_pow h))
    have hqc := (hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).resolve_left hn
    rw [fac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at hdq
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, hdq.trans ?_, ?_⟩
    · exact Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^c.factorization q)
        (Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc0⟩)
    · exact Finset.prod_ne_zero_iff.mpr fun q _ => by omega
