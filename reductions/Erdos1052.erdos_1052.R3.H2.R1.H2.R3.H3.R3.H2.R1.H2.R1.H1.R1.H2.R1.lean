import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ q ∈ n.primeFactors, ∀ U ⊆ n.primeFactors.erase 2,
      (∀ p ∈ U, p ∣ q ^ n.factorization q + 1) →
      (∀ p ∈ U, ∀ r ∈ U, p ∣ r ^ n.factorization r + 1 → p = r) →
      (U.image fun p => orderOf (q : ZMod p)).card ≤ D
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ q ∈ n.primeFactors, ∀ U ⊆ n.primeFactors.erase 2,
      (∀ p ∈ U, p ∣ q ^ n.factorization q + 1) →
      (∀ p ∈ U, ∀ r ∈ U, p ∣ r ^ n.factorization r + 1 → p = r) →
      ∀ d : ℕ, (U.filter fun p => orderOf (q : ZMod p) = d).card ≤ D
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A * B, ?_⟩
  intro n hn hk q hq U hu hs hi
  let f := fun p : ℕ => orderOf (q : ZMod p)
  let S := U.image f
  let F := fun d => U.filter fun p => f p = d
  have hS : S.card ≤ A := ha n hn hk q hq U hu hs hi
  have cover : U ⊆ S.biUnion F := fun p hp => Finset.mem_biUnion.mpr
    ⟨f p, Finset.mem_image_of_mem f hp, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  calc
    U.card ≤ (S.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ d ∈ S, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ S, B := Finset.sum_le_sum fun d _ => hb n hn hk q hq U hu hs hi d
    _ = S.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hS
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1_H2_R1
