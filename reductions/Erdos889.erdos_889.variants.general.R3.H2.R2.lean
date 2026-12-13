import OMAReductions.R_Erdos889_erdos_889_variants_general_R3

/-!
Count distinct prime divisors across a whole block, with no ordering or
freshness condition. Starting the block at n + l costs at most l + K
small primes for a block of length K. A density surplus of l + 1 pays
for this loss even when K = 1.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R2

open Finset Filter

/-- A prime dividing two terms divides their positive difference. -/
def H1 : Prop :=
  ∀ n i k p : ℕ, i < k → p.Prime → p ∣ n + i → p ∣ n + k → p ≤ k - i

/-- Uniform growth of the maximal number of distinct prime divisors per
term of a consecutive product, counting each prime just once globally. -/
def H2 : Prop :=
  ∀ A : ℕ, ∀ᶠ x : ℕ in atTop, ∃ K : ℕ, 0 < K ∧
    A * K < ((range K).biUnion fun j => (x + j).primeFactors).card

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R3.H2 := by
  intro gap density l M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (density (M + (l + 1)))
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  obtain ⟨K, hK, hcount⟩ := hN (n + l) (by omega)
  let fresh (j : ℕ) := (n + (l + j)).primeFactors.filter
    (fun p => ∀ i ∈ range (l + j), ¬ p ∣ n + i)
  have cover : ((range K).biUnion fun j => (n + l + j).primeFactors) ⊆
      range (l + K) ∪ (range K).biUnion fresh := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
    rw [Nat.add_assoc] at hpj
    apply mem_union.mpr
    by_cases small : p < l + K
    · exact Or.inl (mem_range.mpr small)
    right
    refine mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hpj, ?_⟩⟩
    intro i hi hd
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hpj
    have := gap n i (l + j) p (mem_range.mp hi) prime hd dvd
    have := mem_range.mp hj
    omega
  by_contra! bad
  have bound : ((range K).biUnion fresh).card ≤ K * M := by
    calc
      _ ≤ ∑ j ∈ range K, (fresh j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ range K, M := sum_le_sum fun j _ => (bad (l + j) (by omega)).le
      _ = K * M := by simp
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at total
  have hl : l ≤ l * K := Nat.le_mul_of_pos_right l hK
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm M K] at hcount
  omega

end OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R2
