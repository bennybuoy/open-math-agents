import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R3

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1

open Finset
open OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3.AGP1057

/- At log X near n^6 / 8 the moduli have log at most O(n²).
One prime r can be discarded to exclude multiples of an exceptional conductor.
The upper bound allows exceptional moduli, including repeated factors in d*q. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (Q : Finset ℕ), N ≤ Q.card →
    (∀ q ∈ Q, Nat.Prime q ∧ Q.card ^ 2 ≤ q) →
    (∏ q ∈ Q, q) ≤ 2 ^ (Q.card ^ 2) →
    ∃ r ∈ Q, ∃ X : ℕ, Q.card ^ 6 * (∏ q ∈ Q, q) < X ∧
      ∀ d : ℕ, d ∣ (∏ q ∈ Q.erase r, q) →
        4 * X ≤ Q.card ^ 6 * ((Ioc 0 X).filter fun m => (d * m + 1).Prime).card ∧
        ∀ q ∈ Q, q * (Q.card ^ 6 * ((Ioc 0 (X / q)).filter fun m => (d * q * m + 1).Prime).card) ≤ 32 * X

/-- Elementary exponential domination, independent of prime distribution. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n W L : ℕ, N ≤ n → 0 < W →
    (1 + Real.log W) ^ 3 ≤ (n : ℝ) → L ≤ (W + 1) ^ n →
    L ≤ 2 ^ (n ^ 2) ∧
    n ^ 6 * ⌈(W : ℝ) * (1 + Real.log L)⌉₊ ≤ 2 ^ (n - 1)

lemma products (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q) :
    ∃ D : Finset ℕ, D.card = 2 ^ S.card ∧
      ∀ d ∈ D, d ∣ ∏ q ∈ S, q := by
  let f (T : Finset ℕ) := ∏ q ∈ T, q
  have sub : ∀ T U : Finset ℕ, T ⊆ S → U ⊆ S → f T = f U → T ⊆ U := by
    intro T U ht hu eq p h
    apply mem_of_prime_dvd_prod (fun q hq => hp q (hu hq)) (hp p (ht h))
    change p ∣ f U
    rw [← eq]
    exact dvd_prod_of_mem (fun q => q) h
  refine ⟨S.powerset.image f, ?_, ?_⟩
  · rw [card_image_of_injOn, card_powerset]
    intro T ht U hu eq
    exact Subset.antisymm (sub T U (mem_powerset.mp ht) (mem_powerset.mp hu) eq)
      (sub U T (mem_powerset.mp hu) (mem_powerset.mp ht) eq.symm)
  · intro d hd
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hd
    exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht)

lemma loss (Q : Finset ℕ) (hn : 32 ≤ Q.card)
    (hb : ∀ q ∈ Q, Q.card ^ 2 ≤ q) (a : ℕ → ℕ) (X : ℕ)
    (ha : ∀ q ∈ Q, q * a q ≤ 32 * X) : ∑ q ∈ Q, a q ≤ X := by
  have hpos : 0 < Q.card := by omega
  apply le_of_mul_le_mul_left _ (show 0 < Q.card ^ 2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ _q ∈ Q, 32 * X := sum_le_sum fun q hq =>
      (Nat.mul_le_mul_right _ (hb q hq)).trans (ha q hq)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3.H2 := by
  rintro ⟨N, hN⟩ ⟨M, hM⟩
  refine ⟨N + M + 32, ?_⟩
  intro Q W hp hn hw hd hl hb
  let L := ∏ q ∈ Q, q
  let A := Q.card ^ 6
  let B := ⌈(W : ℝ) * (1 + Real.log L)⌉₊
  have hpos : 0 < Q.card := by omega
  have hap : 0 < A := by unfold A; positivity
  have hL : L ≤ (W + 1) ^ Q.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := Nat.le_of_dvd hw (hd q hq)
    omega
  obtain ⟨hsize, hB⟩ := hM Q.card W L (by omega) hw hl hL
  obtain ⟨r, hr, X, hx, hest⟩ := hN Q (by omega) (fun q h => ⟨hp q h, hb q h⟩) hsize
  obtain ⟨D, hc, hD⟩ := products (Q.erase r) (fun q h => hp q (mem_of_mem_erase h))
  rw [card_erase_of_mem hr] at hc
  have hbudget : A * B ≤ D.card := hc.symm ▸ hB
  have hLp : 0 < L := prod_pos fun q h => (hp q h).pos
  change A * L < X at hx
  refine ⟨D, B, L, X, ?_, (Nat.le_mul_of_pos_left L hap).trans_lt hx,
    fun q h => Nat.le_of_dvd hLp (dvd_prod_of_mem (fun i => i) h), Nat.le_ceil _, ?_⟩
  · intro d h
    have he : 0 < ∏ q ∈ Q.erase r, q :=
      prod_pos fun q hq => (hp q (mem_of_mem_erase hq)).pos
    have hle := Nat.le_of_dvd he (hD d h)
    rw [← mul_prod_erase Q (fun i => i) hr]
    exact ⟨Nat.pos_of_dvd_of_pos (hD d h) he,
      hle.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right (hp r hr).one_lt he),
      dvd_mul_of_dvd_right (hD d h) r⟩
  · let countAP (d Z : ℕ) := ((Ioc 0 Z).filter fun m => (d * m + 1).Prime).card
    let bad (d : ℕ) := ∑ q ∈ Q, countAP (d * q) (X / q)
    have one : ∀ d ∈ D, X + A * countAP d L + A * bad d ≤ A * countAP d X := by
      intro d h
      obtain ⟨lo, up⟩ := hest d (hD d h)
      have small : countAP d L ≤ L := by
        unfold countAP
        exact (card_filter_le _ _).trans (by simp)
      have low := Nat.mul_le_mul_left A small
      have high : A * bad d ≤ X := by
        unfold bad
        rw [mul_sum]
        exact loss Q (by omega) hb _ X up
      change 4 * X ≤ A * countAP d X at lo
      omega
    have total := sum_le_sum one
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
      ← mul_sum, ← mul_sum, ← mul_sum] at total
    change (X - L) * B + (∑ d ∈ D, countAP d L) + (∑ d ∈ D, bad d) ≤
      ∑ d ∈ D, countAP d X
    apply le_of_mul_le_mul_left _ hap
    rw [mul_add, mul_add]
    apply le_trans _ total
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    rw [mul_comm (X - L), ← mul_assoc]
    exact Nat.mul_le_mul hbudget (Nat.sub_le _ _)

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1
