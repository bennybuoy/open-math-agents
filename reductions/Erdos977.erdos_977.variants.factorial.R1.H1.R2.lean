import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R1

/-!
Split the loss from repeated primes between square and cube divisors.
The two open estimates concern only congruences n! ≡ -1 modulo perfect
powers. They are sufficient conditions and may be stronger together than
the desired estimate. H3 is elementary: take the products of p^(k/2)
and p^(k/3) over the prime powers p^k exactly dividing m, with integer
division. Then k ≤ 1 + k/2 + 2*(k/3), as can be checked modulo six.
-/

open Nat Finset

namespace OMA.R_Erdos977_erdos_977_variants_factorial_R1_H1_R2

/-- Bound the roots of square divisors of factorial successors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n d : ℕ, d ^ 2 ∣ n.factorial + 1 →
    d ^ 6 ≤ A * (n.factorial + 1) * primorial n ^ 3

/-- Bound the roots of cube divisors of factorial successors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n e : ℕ, e ^ 3 ∣ n.factorial + 1 →
    e ^ 12 ≤ B * (n.factorial + 1) * primorial n ^ 3

/-- Simultaneous extraction of square and cube divisors. -/
def H3 : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∃ d e : ℕ, d ^ 2 ∣ m ∧ e ^ 3 ∣ m ∧
    m ≤ (∏ p ∈ m.primeFactors, p) * d * e ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos977_erdos_977_variants_factorial_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ extract
  refine ⟨A * B + 1, ?_⟩
  intro n
  let c := n.factorial + 1
  let r := ∏ p ∈ c.primeFactors, p
  let t := primorial n
  have hc : 0 < c := Nat.succ_pos _
  obtain ⟨d, e, hd, he, h⟩ := extract c hc.ne'
  change c ^ 2 ≤ (A * B + 1) * (t * r) ^ 3
  have hAB : A * B ≤ (A * B + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have bound : (c ^ 2) ^ 2 * c ^ 2 ≤ ((A * B + 1) * (t * r) ^ 3) ^ 2 * c ^ 2 := by
    calc
      (c ^ 2) ^ 2 * c ^ 2 = c ^ 6 := by ring
      _ ≤ (r * d * e ^ 2) ^ 6 := Nat.pow_le_pow_left h 6
      _ = r ^ 6 * (d ^ 6 * e ^ 12) := by ring
      _ ≤ r ^ 6 * ((A * c * t ^ 3) * (B * c * t ^ 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (ha n d hd) (hb n e he))
      _ = A * B * ((t * r) ^ 6 * c ^ 2) := by ring
      _ ≤ (A * B + 1) ^ 2 * ((t * r) ^ 6 * c ^ 2) := Nat.mul_le_mul_right _ hAB
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
    (Nat.le_of_mul_le_mul_right bound (pow_pos hc 2))

end OMA.R_Erdos977_erdos_977_variants_factorial_R1_H1_R2
