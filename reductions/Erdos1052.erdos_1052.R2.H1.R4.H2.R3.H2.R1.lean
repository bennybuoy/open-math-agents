import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 → (∀ p ∈ R, p ≤ K) →
    ∀ q ∈ R, ((n.primeFactors \ R).filter
      (fun p => q ∣ 1 + p ^ n.factorization p)).card ≤ C

def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 → (∀ p ∈ R, p ≤ K) →
    ∀ q ∈ R, ∀ p ∈ n.primeFactors \ R,
      ¬ q ^ (B + 1) ∣ 1 + p ^ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3.H2 := by
  intro hc hb K
  obtain ⟨C, hC⟩ := hc K
  obtain ⟨B, hB⟩ := hb K
  refine ⟨C * B, ?_⟩
  intro n hn
  dsimp only
  intro hs ha hk q hq
  let R := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
  let T := n.primeFactors \ R
  let F := fun p : ℕ => 1 + p ^ n.factorization p
  let U := T.filter (fun p => q ∣ F p)
  have hcard : U.card ≤ C := hC n hn hs ha hk q hq
  have hle (p : ℕ) (hp : p ∈ T) : (F p).factorization q ≤ B := by
    by_contra! h
    apply hB n hn hs ha hk q hq p hp
    exact (pow_dvd_pow q h).trans (Nat.ordProj_dvd (F p) q)
  change (∏ p ∈ T, F p).factorization q ≤ C * B
  rw [Nat.factorization_prod (fun p _ => by dsimp [F]; positivity),
    Finsupp.finsetSum_apply]
  calc
    ∑ p ∈ T, (F p).factorization q = ∑ p ∈ U, (F p).factorization q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpu
      exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hpu (Finset.mem_filter.mpr ⟨hp, hd⟩)
    _ ≤ ∑ _p ∈ U, B := Finset.sum_le_sum fun p hp =>
      hle p (Finset.mem_filter.mp hp).1
    _ = U.card * B := by simp
    _ ≤ C * B := Nat.mul_le_mul_right _ hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H2_R1
