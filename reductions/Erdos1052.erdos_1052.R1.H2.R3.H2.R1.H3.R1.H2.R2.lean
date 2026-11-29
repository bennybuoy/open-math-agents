import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n ≠ 0 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (p ^ n.factorization p + 1)

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 →
    padicValNat 2 (p ^ e + 1) = if Odd e then padicValNat 2 (p + 1) else 1

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∑ p ∈ n.primeFactors.erase 2,
      if Odd (n.factorization p) then padicValNat 2 (p + 1) else 1) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H2 := by
  intro hbal hlift ⟨B, hB⟩
  refine ⟨B, fun n hn hrep => ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨p, _, _, hp⟩ := hrep
    simp at hp
  have hb := hbal n hn hn0
  have hs := hB n hn hrep
  have heq := Finset.sum_congr (s₁ := n.primeFactors.erase 2) rfl
    (fun p hp => hlift p (n.factorization p)
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      (Finset.ne_of_mem_erase hp))
  rw [heq] at hb
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2
