import OMAReductions.R_Erdos1052_erdos_1052_R16_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R16_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R16 hiding H1 H2 H3 main

/-- Each selected factor consumes at least one copy of 3 in the product. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (n : ℕ), 0 < n →
    (∏ p ∈ S, f p) = 2 * n →
    (S.filter (fun p => 3 ∣ f p)).card ≤ padicValNat 3 n

/-- Control the exponent of the single odd prime 3. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    n.factorization 3 ≠ 1 → padicValNat 3 n ≤ B

/-- With bounded ternary valuation, count only the prime powers that
do not contribute to the ternary valuation of the product. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    n.factorization 3 ≠ 1 → padicValNat 3 n ≤ B →
    (n.primeFactors.filter (fun p => ¬ 3 ∣ 1 + p ^ n.factorization p)).card ≤ K

theorem contribution_bound : H1 := by
  intro S f n hn he
  have hd : 3 ^ (S.filter (fun p => 3 ∣ f p)).card ∣ 2 * n := by
    rw [← he, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ (fun p hp => (mem_filter.mp hp).2)).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hd
  rw [padicValNat.mul (by norm_num) hn.ne', show padicValNat 3 2 = 0 by exact padicValNat.eq_zero_of_not_dvd (by decide),
    zero_add] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R16_H3_R1.H2 := by
  rintro h1 ⟨B, hb⟩ h3
  obtain ⟨K, hk⟩ := h3 B
  obtain ⟨A, ha⟩ := (((Set.finite_Iic (B + K)).biUnion
    fun k _ => finite_card_primeFactors k).image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  rintro n ⟨hn, he⟩ _ hne _ _ _ _ _
  have hv := hb n hn he hne
  have hu := hk n hn he hne hv
  have ht := (h1 n.primeFactors (fun p => 1 + p ^ n.factorization p) n hn he).trans hv
  have hc : n.primeFactors.card ≤ B + K := by
    rw [← card_filter_add_card_filter_not (fun p => 3 ∣ 1 + p ^ n.factorization p)]
    exact Nat.add_le_add ht hu
  have hp : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', ← sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at he
    omega
  apply ha
  exact ⟨n, Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hc, hp, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R16_H3_R1_H2_R1
