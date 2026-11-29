import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R2 of step Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2

/-- The uniform prime-count bound specific to this branch. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card ≤ K

/-- Fixed prime-count finiteness for unitary perfect numbers, in bounded form. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H4 := by
  intro hcount hfixed
  obtain ⟨K, hK⟩ := hcount
  obtain ⟨A, hA⟩ := hfixed K
  refine ⟨A, ?_⟩
  intro n hn hsq ha hfour hthree hfive hres hprod hsub hcard hprime
  exact hA n hn (hK n hn hsq ha hfour hthree hfive hres hprod hsub hcard hprime)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2
