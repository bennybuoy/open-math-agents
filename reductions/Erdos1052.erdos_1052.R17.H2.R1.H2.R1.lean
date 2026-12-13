import OMAReductions.R_Erdos1052_erdos_1052_R17_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R17_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R17 hiding H1 H2 main

/-- Extract the multiplier from the deficiency of the odd part. -/
def H1 : Prop :=
  ∀ x u v : ℕ, 0 < v → 0 < x → (1 + x) * u = 2 * (x * v) →
    u < 2 * v ∧ 2 * v - u ∣ u ∧ u / (2 * v - u) = x

theorem deficiency : H1 := by
  intro x u v hv hx h
  have he : u + x * u = x * (2 * v) := by
    linear_combination h
  have hu : 0 < u := by
    by_contra! hz
    have : 0 < 2 * (x * v) := by positivity
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
    omega
  have hlt : u < 2 * v := by
    apply lt_of_mul_lt_mul_left (a := x) <;> omega
  have hd : u = (2 * v - u) * x := by
    rw [Nat.sub_mul, mul_comm _ x, mul_comm u x]
    omega
  exact ⟨hlt, ⟨x, hd⟩, by
    conv => lhs; arg 1; rw [hd]
    exact Nat.mul_div_cancel_left _ (by omega)⟩

/-- Bound the number of distinct odd bases in deficient products whose
deficiency divides the shifted product with power-of-two quotient. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) →
    let v := ∏ p ∈ S, p ^ e p
    let u := ∏ p ∈ S, (1 + p ^ e p)
    u < 2 * v → 2 * v - u ∣ u → (u / (2 * v - u)).primeFactors = {2} →
    S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R17_H2_R1.H2 := by
  rintro h1 ⟨K, h2⟩
  have hf := (Set.finite_Iic (K + 1)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  rintro n ⟨hn, h⟩ ha _ _ _ _ _
  have hp : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', ← Finset.sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at h
    omega
  have he : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have hm : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.ne'⟩
    by_contra hd
    exact he.ne' (Nat.factorization_eq_zero_of_not_dvd hd)
  let S := n.primeFactors.erase 2
  have hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hmem
    obtain ⟨hne, hmem'⟩ := mem_erase.mp hmem
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hmem'
    exact ⟨pr, hne, pr.factorization_pos_of_dvd hn.ne' hd⟩
  have hv : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    prod_pos fun p hmem => pow_pos (hs p hmem).1.pos _
  have hnprod := prod_primeFactors_pow_self hn.ne'
  rw [← prod_erase_mul _ _ hm, mul_comm] at hnprod
  rw [← prod_erase_mul _ _ hm, mul_comm] at h
  conv at h => rhs; rw [← hnprod]
  obtain ⟨hlt, hd, hq⟩ := h1 (2 ^ n.factorization 2) _ _ hv (by positivity) h
  have hk := h2 S n.factorization hs hlt hd (by
    rw [hq, Nat.primeFactors_prime_pow he.ne' Nat.prime_two])
  have hc : n.primeFactors.card ≤ K + 1 := by
    have : S.card + 1 = n.primeFactors.card := card_erase_add_one hm
    omega
  exact hA (Set.mem_image_of_mem _ (Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hc) ⟨hp, rfl⟩))

end OMA.R_Erdos1052_erdos_1052_R17_H2_R1_H2_R1
