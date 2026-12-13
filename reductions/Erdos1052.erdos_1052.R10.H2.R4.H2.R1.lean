import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R4

/-!
Count Euler factors coprime to 15. Every other factor spends at least one
unit of the combined 3- and 5-adic valuation. The two remaining estimates
allow linear growth, with slopes 2/5 and 1/2 leaving a gap of 1/10.
-/

namespace OMA.R_Erdos1052_erdos_1052_R10_H2_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R10_H2_R4

/-- A simultaneous support inequality, including the factor at 2. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ (n.primeFactors.filter fun p =>
      ¬ 3 ∣ 1 + p ^ n.factorization p ∧ ¬ 5 ∣ 1 + p ^ n.factorization p).card + (n.factorization 3 + n.factorization 5)

/-- Control concentration of multiplicities at 3 and 5. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → 5 ∣ n →
    5 * (n.factorization 3 + n.factorization 5) ≤ 2 * n.primeFactors.card + C

/-- Upper discrepancy estimate for the Euler factors that are units modulo 15. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → 5 ∣ n →
    2 * (n.primeFactors.filter fun p =>
      ¬ 3 ∣ 1 + p ^ n.factorization p ∧ ¬ 5 ∣ 1 + p ^ n.factorization p).card ≤ n.primeFactors.card + D

theorem odd_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : ¬ q ∣ 2) :
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q) =
      n.factorization q := by
  have h := congrArg (fun x : ℕ => x.factorization q) (prod_eq_two_mul hn)
  have hz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 :=
    fun _ _ => by positivity
  rw [Nat.factorization_prod hz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq, zero_add] at h
  exact h

theorem support_bound : H1 := by
  intro n hn
  rw [← odd_balance hn (by decide : ¬ 3 ∣ 2), ← odd_balance hn (by decide : ¬ 5 ∣ 2),
    ← Finset.sum_add_distrib]
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  have he : n.primeFactors.card = ∑ _p ∈ n.primeFactors, (1 : ℕ) := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro p _
  have hz : 1 + p ^ n.factorization p ≠ 0 := by positivity
  by_cases h3 : 3 ∣ 1 + p ^ n.factorization p
  · have h := (show Nat.Prime 3 by decide).factorization_pos_of_dvd hz h3
    omega
  by_cases h5 : 5 ∣ 1 + p ^ n.factorization p
  · have h := (show Nat.Prime 5 by decide).factorization_pos_of_dvd hz h5
    omega
  simp [h3, h5]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R10_H2_R4.H2 := by
  intro h1 h2 h3
  obtain ⟨C, hc⟩ := h2
  obtain ⟨D, hd⟩ := h3
  have hf := (Set.finite_Iic (2 * C + 5 * D)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha h5 _ _ _
  have hk : n.primeFactors.card ≤ 2 * C + 5 * D := by
    have := h1 n hn
    have hC := hc n hn ha h5
    have hD := hd n hn ha h5
    omega
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R10_H2_R4_H2_R1
