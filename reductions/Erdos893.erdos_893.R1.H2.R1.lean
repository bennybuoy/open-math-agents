import OMAReductions.R_Erdos893_erdos_893_R1

open Finset

namespace OMA.R_Erdos893_erdos_893_R1_H2_R1

/-- A common divisor divides the difference 2 and is odd. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 ^ k - 1) (2 ^ k + 1)

/-- For each fixed threshold, at least half the Mersenne divisor weight
eventually lies on indices whose plus factor has at least that many divisors. -/
def H2 : Prop :=
  let weight (k : ℕ) : ℕ :=
    ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∑ k ∈ Icc 1 n, weight k ≤
      2 * ∑ k ∈ (Icc 1 n).filter (fun k => B ≤ (2 ^ k + 1).divisors.card), weight k

theorem main : H1 → H2 → OMA.R_Erdos893_erdos_893_R1.H2 := by
  let weight (k : ℕ) : ℕ :=
    ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)
  intro cop mass M
  obtain ⟨N, hN⟩ := mass (2 * (M + 1))
  refine ⟨N, fun n hn => ?_⟩
  let s := (Icc 1 n).filter (fun k => 2 * (M + 1) ≤ (2 ^ k + 1).divisors.card)
  have hw (k : ℕ) (hk : 1 ≤ k) : weight k = (2 ^ k - 1).divisors.card := by
    have hp : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) (by omega)
    exact (Nat.card_divisors (by omega : 2 ^ k - 1 ≠ 0)).symm
  have bound : (M + 1) * (∑ k ∈ Icc 1 n, weight k) ≤ ∑ j ∈ Icc 1 (2 * n), weight j := by
    calc
      _ ≤ (M + 1) * (2 * ∑ k ∈ s, weight k) := Nat.mul_le_mul_left _ (hN n hn)
      _ = 2 * (M + 1) * ∑ k ∈ s, weight k := by ring
      _ ≤ ∑ k ∈ s, weight (2 * k) := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro k hk
        obtain ⟨hk', hb⟩ := mem_filter.mp hk
        have h := (mem_Icc.mp hk').1
        have he : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
          rw [two_mul, pow_add, Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one]
          have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
          omega
        rw [hw k h, hw (2 * k) (by omega), he, (cop k h).card_divisors_mul, mul_comm]
        exact Nat.mul_le_mul_left _ hb
      _ = ∑ j ∈ s.image (fun k => 2 * k), weight j := by
        symm
        apply sum_image
        intro a _ b _ hab
        dsimp at hab
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro j hj
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
        obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hk).1
        exact mem_Icc.mpr ⟨by omega, by omega⟩
  have split : Icc 1 (2 * n) = Icc 1 n ∪ Icc (n + 1) (2 * n) := by
    ext k
    simp only [mem_Icc, mem_union]
    omega
  have dis : Disjoint (Icc 1 n) (Icc (n + 1) (2 * n)) := by
    simp only [disjoint_left, mem_Icc]
    omega
  rw [split, sum_union dis, add_mul, one_mul, add_comm (M * _)] at bound
  exact Nat.le_of_add_le_add_left bound

end OMA.R_Erdos893_erdos_893_R1_H2_R1
