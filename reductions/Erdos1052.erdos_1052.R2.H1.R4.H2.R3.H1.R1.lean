import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

/-- Bound the odd prime factors of n along the outgoing divisors of q + 1. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 →
    ∀ q ∈ R, (∃ p ∈ n.primeFactors,
      (p ∉ R ∨ p < q) ∧ q ∣ 1 + p ^ n.factorization p) →
    ∀ r ∈ n.primeFactors, r ∣ q + 1 → r ≤ B

/-- For primes in a fixed interval, bound the depth of the congruence
q ≡ -1 modulo powers of each prime. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 →
    ∀ q ∈ R, (∃ p ∈ n.primeFactors,
      (p ∉ R ∨ p < q) ∧ q ∣ 1 + p ^ n.factorization p) →
    ∀ r ∈ (q + 1).primeFactors, r ≤ B → (q + 1).factorization r ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3.H1 := by
  rintro ⟨b, hb⟩ h
  let B := max 2 b
  obtain ⟨E, hE⟩ := h B
  refine ⟨(B ^ E) ^ B, ?_⟩
  intro n hn
  dsimp only
  intro hs ha q hq hedge
  obtain ⟨hm, _, _, ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨hnpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbal
  have hd : q + 1 ∣ 2 * n := by
    rw [← hbal]
    have hd₁ : q + 1 ∣ 1 + q ^ n.factorization q := by
      simpa only [one_pow, add_comm 1] using ho.nat_add_dvd_pow_add_pow q 1
    exact hd₁.trans (Finset.dvd_prod_of_mem _ hm)
  let T := (q + 1).primeFactors
  have hrB : ∀ r ∈ T, r ≤ B := by
    intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    have dr := Nat.dvd_of_mem_primeFactors hr
    rcases pr.dvd_mul.mp (dr.trans hd) with h2 | hN
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h2).trans (le_max_left ..)
    · exact (hb n hn hs ha q hq hedge r (Nat.mem_primeFactors.mpr ⟨pr, hN, hnpos.ne'⟩)
        dr).trans (le_max_right ..)
  have hc : T.card ≤ B := by
    have hi : T ⊆ Finset.Icc 1 B := fun r hr =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).pos, hrB r hr⟩
    simpa using Finset.card_le_card hi
  calc
    q ≤ q + 1 := Nat.le_succ _
    _ = ∏ r ∈ T, r ^ (q + 1).factorization r :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    _ ≤ ∏ _r ∈ T, B ^ E := by
      refine Finset.prod_le_prod' fun r hr => ?_
      exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos
        (hE n hn hs ha q hq hedge r hr (hrB r hr))).trans (Nat.pow_le_pow_left (hrB r hr) E)
    _ = (B ^ E) ^ T.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos (show 0 < B by dsimp [B]; omega) _) hc

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H1_R1
