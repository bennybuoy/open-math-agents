import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2.H3 := by
  rintro ⟨K, hK⟩ hfin
  obtain ⟨M, hM⟩ := hfin K
  refine ⟨M, ?_⟩
  intro n hn hs S hS hz hp
  exact (Nat.div_le_self _ _).trans (hM n hn (hK n hn hs S hS hz hp))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2
