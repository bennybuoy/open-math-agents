import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3

open Finset Filter
open scoped ArithmeticFunction.sigma Classical

/-- Split off every odd prime of exponent one, using multiplicativity of sigma. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (d : ℕ) (s : Finset ℕ),
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ d → p ^ 2 ∣ d) ∧
    (∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ d) ∧ k = d * s.prod id ∧
    k * σ 1 k = d * σ 1 d * (∏ p ∈ s, p * (p + 1))

/-- After cancelling common factors, the largest remaining prime cannot
divide any opposite factor q or q+1, since smaller odd primes differ by at least two. -/
def H2 : Prop :=
  ∀ (d : ℕ) (s t : Finset ℕ),
    (∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ d) → (∀ p ∈ t, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ d) →
    (∏ p ∈ s, p * (p + 1)) = (∏ p ∈ t, p * (p + 1)) → s = t

/-- Count only distinct cores admitting a completion by odd prime blocks. -/
def H3 : Prop :=
  ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    ((n.divisors.filter fun d => (∀ p : ℕ, p.Prime → 2 < p → p ∣ d → p ^ 2 ∣ d) ∧ ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ d) ∧ n = d * σ 1 d * (∏ p ∈ s, p * (p + 1))).card : ℝ) ≤
        (Real.log (n : ℝ)) ^ m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1.H2 := by
  rintro split unique ⟨m, bound⟩
  refine ⟨m, ?_⟩
  filter_upwards [bound, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  choose! D S hD using split
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn D
  · intro k hk
    obtain ⟨hkdiv, _, he⟩ := Finset.mem_filter.mp hk
    obtain ⟨hc, ha, heq, hw⟩ := hD k (Nat.pos_of_mem_divisors hkdiv)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hnpos.ne'⟩,
      hc, S k, ha, he.symm.trans hw⟩
    exact Nat.dvd_trans (show D k ∣ k from ⟨(S k).prod id, heq⟩)
      (Nat.mem_divisors.mp hkdiv).1
  · intro a ha b hb hab
    obtain ⟨had, _, ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbd, _, eb⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, sa, ka, wa⟩ := hD a (Nat.pos_of_mem_divisors had)
    obtain ⟨_, sb, kb, wb⟩ := hD b (Nat.pos_of_mem_divisors hbd)
    rw [hab] at sa ka wa
    have eq := wa.symm.trans (ea.trans (eb.symm.trans wb))
    have hp : 0 < D b * σ 1 (D b) := by
      by_contra! h
      rw [wb, Nat.eq_zero_of_le_zero h, zero_mul] at eb
      omega
    have hs := unique (D b) _ _ sa sb (Nat.eq_of_mul_eq_mul_left hp eq)
    rw [hs] at ka
    exact ka.trans kb.symm

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3
