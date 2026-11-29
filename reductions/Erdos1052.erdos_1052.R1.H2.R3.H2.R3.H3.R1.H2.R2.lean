import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1_H2_R2

-- For at most four odd components the odd unitary divisor sum ratio is
-- at most (4/3)(6/5)(8/7)(12/11) = 2304/1155. Even after multiplying
-- by 513/512 the ratio is strictly less than two.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ 4 → padicValNat 2 n ≤ 8

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ (n.primeFactors.erase 2).card →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro small large
  obtain ⟨B, bound⟩ := large
  refine ⟨max 8 B, fun n hn repeated => ?_⟩
  by_cases few : (n.primeFactors.erase 2).card ≤ 4
  · exact le_trans (small n hn few) (le_max_left _ _)
  · exact le_trans (bound n hn (by omega) repeated) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1_H2_R2
