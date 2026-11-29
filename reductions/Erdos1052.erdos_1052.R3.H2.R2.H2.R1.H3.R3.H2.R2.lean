import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R2 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2

-- An odd component of exponent one is needed to reach abundancy two.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1

-- Mixed odd parts have both a prime occurring once and a repeated prime.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1) →
    ¬ Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3.H2 := by
  intro hsingle hmixed
  obtain ⟨A, hA⟩ := hmixed
  exact ⟨A, fun n hn => hA n hn (hsingle n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2
