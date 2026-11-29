import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2

-- Bound the number of components in the exceptional family.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    n.primeFactors.card ≤ K

-- For fixed component count the balance product is strictly decreasing
-- in each prime power. Distinct solutions thus form an antichain of
-- tuples of naturals, which is finite by Dickson's lemma.
def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1.H2 := by
  rintro ⟨K, hK⟩ hfinite
  obtain ⟨M, hM⟩ := hfinite K
  refine ⟨M, ?_⟩
  intro n hn hsq S hS hbad ha hd
  exact (Nat.div_le_self _ _).trans (hM n hn (hK n hn hsq S hS hbad ha hd))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2
