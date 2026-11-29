import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3_H1_R1

open Polynomial

/-- The cyclotomic value exceeds the largest prime factor of its index. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 < d →
    (2 * d).primeFactors.sup id < ((cyclotomic (2 * d) ℤ).eval 2).natAbs

/-- The part supported on primes dividing the index divides its largest prime factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∀ p : ℕ, p.Prime → p ∣ ((cyclotomic n ℤ).eval 2).natAbs → p ∣ n) →
    ((cyclotomic n ℤ).eval 2).natAbs ∣ n.primeFactors.sup id

/-- Away from the index, reduction of a cyclotomic root preserves its exact order. -/
def H3 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → ¬ p ∣ n →
    p ∣ ((cyclotomic n ℤ).eval 2).natAbs → orderOf (2 : ZMod p) = n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3.H1 := by
  intro size bad good d hd
  have hn : 2 < 2 * d := by omega
  have hpos : 0 < (2 * d).primeFactors.sup id := by
    have hm := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_right 2 d, (by omega : 2 * d ≠ 0)⟩
    exact lt_of_lt_of_le (by decide : 0 < 2) (Finset.le_sup (f := id) hm)
  by_cases hall : ∀ p : ℕ, p.Prime →
      p ∣ ((cyclotomic (2 * d) ℤ).eval 2).natAbs → p ∣ 2 * d
  · exact False.elim ((size d hd).not_ge (Nat.le_of_dvd hpos (bad _ hn hall)))
  push_neg at hall
  obtain ⟨p, hp, hv, hpn⟩ := hall
  have ho := good _ _ (by omega) hp hpn hv
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_, ho⟩
  have hs : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← ho, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hs with he | he
  · have ht := orderOf_dvd_of_pow_eq_one he
    rw [ho] at ht
    have := Nat.le_of_dvd (by omega : 0 < d) ht
    omega
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp [he]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3_H1_R1
