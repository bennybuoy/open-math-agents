import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H2_R1

/-- Bound the number of exact prime powers whose successors supply a factor of three. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)).card ≤ K

/-- Bound the multiplicity of three supplied by any single exact prime power. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H2 := by
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨3 ^ (K * M) + 1, ?_⟩
  intro n hn q _ _ hd
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let S := n.primeFactors.filter (fun p => 3 ∣ f p)
  have hbalance := congrArg (fun t : ℕ => t.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  change (∏ p ∈ n.primeFactors, f p).factorization 3 = (2 * n).factorization 3 at hbalance
  rw [Nat.factorization_prod_apply (fun p _ => by dsimp [f]; omega),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
    Nat.factorization_def n Nat.prime_three] at hbalance
  have he : padicValNat 3 n ≤ K * M := calc
    padicValNat 3 n = ∑ p ∈ n.primeFactors, (f p).factorization 3 := hbalance.symm
    _ = ∑ p ∈ S, (f p).factorization 3 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hout
      exact Nat.factorization_eq_zero_of_not_dvd (fun h => hout (Finset.mem_filter.mpr ⟨hp, h⟩))
    _ ≤ ∑ _p ∈ S, M := Finset.sum_le_sum fun p hp => hM n hn p (Finset.mem_filter.mp hp).1
    _ = S.card * M := by simp
    _ ≤ K * M := Nat.mul_le_mul_right M (hK n hn)
  exact (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) he) 1)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H2_R1
