import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R2

open Finset Filter
open scoped ArithmeticFunction.omega

/-- Elementary smoothness obstruction. If 9 divides the difference then 6 divides k
and 7 divides the difference. If 16 divides it then 4 divides k and 13 divides
the difference. Otherwise the smooth product is at most 24. -/
def H1 : Prop :=
  ∀ x y k : ℕ, 24 < 2 ^ x * 3 ^ y → 2 ^ x * 3 ^ y + 1 ≠ 5 ^ k

/-- Remaining windows after sieving the two common offsets by 5.
For a,b ≥ 2 only the residues 1 and 4 modulo 5 remain. -/
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2 ^ a * 3 ^ b →
    (a = 1 ∨ M % 5 ≠ 3) → (b = 1 ∨ M % 5 ≠ 2) →
    ∀ i : ℕ, i ≤ 2 → ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

lemma offset (h : H1) (c x y : ℕ) (hc : c.Prime) (hc5 : c ≠ 5)
    (hd : c ∣ 2 ^ x * 3 ^ y) (hl : 24 < 2 ^ x * 3 ^ y)
    (hf : 5 ∣ c * (2 ^ x * 3 ^ y + 1)) :
    3 ≤ ω (c * (2 ^ x * 3 ^ y + 1)) := by
  let n := 2 ^ x * 3 ^ y + 1
  have hn : n ≠ 0 := by unfold n; omega
  have hm : c * n ≠ 0 := mul_ne_zero hc.ne_zero hn
  change 3 ≤ ω (c * n)
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, ← Nat.primeFactors]
  by_contra! hsmall
  have sub : ({c, 5} : Finset ℕ) ⊆ (c * n).primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primeFactors.mpr ⟨hc, dvd_mul_right _ _, hm⟩
    · rw [mem_singleton.mp hp]
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, hf, hm⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair hc5]; omega)
  have hnc : ¬ c ∣ n := by
    intro d
    exact hc.not_dvd_one ((Nat.dvd_add_right hd).mp d)
  have he : n.primeFactors = {5} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp', dp, _⟩ := Nat.mem_primeFactors.mp hp
      have t : p ∈ (c * n).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp', dvd_mul_of_dvd_right dp _, hm⟩
      rw [← eq, mem_insert] at t
      exact t.resolve_left (fun e => hnc (e ▸ dp))
    · intro hp
      rw [mem_singleton.mp hp]
      have p5 : Nat.Prime 5 := by norm_num
      exact Nat.mem_primeFactors.mpr ⟨p5, (p5.dvd_mul.mp hf).resolve_left
        (fun d => hc5 ((Nat.prime_dvd_prime_iff_eq p5 hc).mp d).symm), hn⟩
  have prod := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization, he, prod_singleton] at prod
  exact h x y _ hl prod.symm

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1.H4 := by
  intro h hr
  filter_upwards [hr, eventually_ge_atTop 75] with M rem hM
  intro a b ha hb e i hi
  by_cases u : a = 1 ∨ M % 5 ≠ 3
  · by_cases v : b = 1 ∨ M % 5 ≠ 2
    · exact rem a b ha hb e u v i hi
    obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
    have E : M = 3 * (2 ^ a * 3 ^ y) := by rw [e, pow_succ]; ring
    refine ⟨M + 3, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show M + 3 = 3 * (2 ^ a * 3 ^ y + 1) by omega]
    exact offset h 3 a y Nat.prime_three (by decide)
      (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) (by omega) (by omega)
  · obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
    have E : M = 2 * (2 ^ x * 3 ^ b) := by rw [e, pow_succ]; ring
    refine ⟨M + 2, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show M + 2 = 2 * (2 ^ x * 3 ^ b + 1) by omega]
    exact offset h 2 x b Nat.prime_two (by decide)
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) (by omega) (by omega)

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R2
