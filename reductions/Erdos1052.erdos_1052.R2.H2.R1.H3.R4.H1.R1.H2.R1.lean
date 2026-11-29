import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1_H2_R1

open scoped BigOperators

-- For bounded tuple length, Dickson's lemma supplies a coordinatewise
-- nondecreasing pair in any infinite sequence of sorted supports.
-- The product of successor ratios then decreases, while the balance
-- equation forces it to increase with the exponent.
def H1 : Prop :=
  ∀ u v k : ℕ, 0 < u → 0 < v →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ p ∈ S, 0 < p) ∧
      (2 ^ a + 1) * u * ∏ p ∈ S, (1 + p) =
        2 ^ (a + 1) * v * ∏ p ∈ S, p}.Finite

-- Uniform bound on the number of odd primes outside the powerful part.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ∀ d ∈ c.divisors, 1 < d →
    ∃ k : ℕ, ∀ a : ℕ, 5 ≤ a → Nat.gcd (2 ^ a + 1) c = d →
      ∀ S : Finset ℕ, 4 ≤ S.card →
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) →
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
        (2 ^ a + 1) / d ∣ ∏ p ∈ S, p →
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p → S.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1.H2 := by
  intro finiteOfBound bound c hc hp hk σ hσ d hd hdlt
  obtain ⟨k, hbound⟩ := bound c hc hp hk hσ d hd hdlt
  have hpos : 0 < σ := by
    dsimp [σ]
    exact Finset.prod_pos fun p _ => Nat.add_pos_left Nat.one_pos _
  have hcpos : 0 < c := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  apply (finiteOfBound σ c k hpos hcpos).subset
  intro a ha
  obtain ⟨ha5, hg, S, hs, hpr, hf, hv, ht, hb⟩ := ha
  exact ⟨S, hbound a ha5 hg S hs hpr hf hv ht hb, fun p h => (hpr p h).1.pos, hb⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1_H2_R1
