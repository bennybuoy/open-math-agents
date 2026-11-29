import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R2

-- Take the valuation of the unitary divisor product. An even exponent
-- contributes one, while an odd exponent contributes the valuation of p + 1.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n →
    padicValNat 2 n + 1 = (∑ p ∈ n.primeFactors.erase 2,
      if Odd (n.factorization p) then padicValNat 2 (p + 1) else 1)

-- The remaining bound involves only the odd primes and exponent parities.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∑ p ∈ n.primeFactors.erase 2,
      if Odd (n.factorization p) then padicValNat 2 (p + 1) else 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1.H2 := by
  intro hsum hbound
  obtain ⟨B, hB⟩ := hbound
  refine ⟨B, ?_⟩
  intro n hn hrep
  cases n with
  | zero => simp
  | succ k =>
    exact (Nat.le_succ _).trans ((hsum _ hn (Nat.succ_pos k)).le.trans (hB _ hn hrep))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R2
