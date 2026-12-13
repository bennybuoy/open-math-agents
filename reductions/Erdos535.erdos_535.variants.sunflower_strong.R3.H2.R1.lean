import OMAReductions.R_Erdos535_erdos_535_variants_sunflower_strong_R3

/-!
# Reduction to finding a coprime matching in a spread family

A unitary divisor d of a is one for which a = d*b with b coprime to d.
For a minimal counterexample, every nontrivial unitary divisor occurs in
less than a C^(-Ω d) fraction of the family. Indeed, dividing that part
by d lowers the rank by Ω d and preserves the forbidden configuration
condition. In this spread case it suffices to find a sunflower with core 1.
-/

namespace OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3_H2_R1

open ArithmeticFunction
open scoped Omega

/-- Unitary links inherit avoidance. A configuration of core e in B
lifts by multiplication to one of core d*e in A. -/
def H1 : Prop :=
  ∀ (r d : ℕ) (A B : Finset ℕ), 1 < d →
    (∀ b ∈ B, d * b ∈ A ∧ Nat.Coprime b d) →
    Erdos535.NoConstantPairwiseGcdCoprimeSubsets r A →
    Erdos535.NoConstantPairwiseGcdCoprimeSubsets r B

/-- A nonempty positive-rank family with all nontrivial unitary links
sufficiently small contains r pairwise coprime members. No avoidance
assumption or lower bound on the family size is imposed. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧
    ∀ (k : ℕ) (A : Finset ℕ), 0 < k → A.Nonempty → Erdos535.AllBigOmega k A →
      (∀ (d : ℕ) (B : Finset ℕ), 1 < d →
        (∀ b ∈ B, d * b ∈ A ∧ Nat.Coprime b d) →
        B.card * C ^ (Ω d) ≤ A.card) →
      ∃ S ⊆ A, S.card = r ∧ (S : Set ℕ).Pairwise Nat.Coprime

theorem main : H1 → H2 → OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3.H2 := by
  intro lift matching r hr
  obtain ⟨C, hC, find⟩ := matching r hr
  refine ⟨C, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA avoid
    by_cases hk : k = 0
    · subst k
      rw [pow_zero]
      apply Finset.card_le_one.mpr
      have unique : ∀ a ∈ A, a = 1 := by
        intro a ha
        obtain ⟨ha₁, ha₀⟩ := hA a ha
        exact (cardFactors_eq_zero_iff_eq_zero_or_one.mp ha₀).resolve_left (by omega)
      exact fun a ha b hb => (unique a ha).trans (unique b hb).symm
    by_contra! large
    have ne : A.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
    have spread : ∀ (d : ℕ) (B : Finset ℕ), 1 < d →
        (∀ b ∈ B, d * b ∈ A ∧ Nat.Coprime b d) →
        B.card * C ^ (Ω d) ≤ A.card := by
      intro d B hd hB
      rcases B.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h]
      have rank : ∀ b ∈ B, 1 ≤ b ∧ Ω d + Ω b = k := by
        intro b hb
        obtain ⟨hp, he⟩ := hA _ (hB b hb).1
        have hb₀ : b ≠ 0 := by
          intro hz
          simp [hz] at hp
        rw [cardFactors_mul (by omega) hb₀] at he
        exact ⟨by omega, he⟩
      have hd₀ := cardFactors_pos_iff_one_lt.mpr hd
      have sum := (rank x hx).2
      have lower : Erdos535.AllBigOmega (k - Ω d) B := by
        intro b hb
        obtain ⟨hp, he⟩ := rank b hb
        exact ⟨hp, by omega⟩
      have bound := ih (k - Ω d) (by omega) B lower (lift r d A B hd hB avoid)
      calc
        _ ≤ C ^ (k - Ω d) * C ^ (Ω d) := Nat.mul_le_mul_right _ bound
        _ = C ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ A.card := large.le
    obtain ⟨S, sub, size, pairs⟩ := find k A (by omega) ne hA spread
    apply avoid S sub size
    exact ⟨1, Nat.zero_lt_one, pairs, fun a _ => ⟨a, by simp, by simp⟩⟩

end OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3_H2_R1
