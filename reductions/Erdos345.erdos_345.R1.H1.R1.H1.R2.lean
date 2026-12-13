import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1

/-! Following Fan and Pollack, arXiv:2510.14167, §3, separate the
exceptional prime from the entropy estimate for divisors of a primorial.
Use x = n^1000, T = n^540 and moduli between x^0.470 and x^0.473.
The fixed slack below Harman's exponent allows a polylogarithmic loss. -/

namespace OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R2

open Finset Filter

/-- Smooth progression estimate with one excluded prime. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, Nat.Prime p ∧
    ∀ d : ℕ, (n^470 ≤ d ∧ d ≤ n^473 ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ d → (p : ℝ) ≤ 1300 * Real.log n) → ¬ p ∣ d →
      n^460 * n^540 ≤ d.totient * (⌊Real.log n⌋₊ + 1)^2 *
        ((Nat.primesLE (n^460 * n^540)).filter (fun r => d ∣ r-1)).card

/-- Pure divisor estimate, uniform in the deleted prime. Take k to be
the product of primes up to 1250 log n except p. Subsets of relative
size about 471/1250 give entropy coefficient about 828, above
(9/20)(1250+540) = 805.5. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Nat.Prime p →
    ∃ k m : ℕ, ∃ D : Finset ℕ, n ≤ k ∧
      Real.exp ((9/20 : ℝ) * Real.log (k * n^540 : ℕ) / Real.log (Real.log k)) ≤ (m : ℝ) ∧
      2 * (⌊Real.log n⌋₊ + 1)^2 * m < D.card ∧
      ∀ d ∈ D, (n^470 ≤ d ∧ d ≤ n^473 ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ d → (p : ℝ) ≤ 1300 * Real.log n) ∧ d ∣ k ∧ ¬ p ∣ d ∧
        2 * n^460 * (d.divisors.card + 2) ≤ d.totient

theorem rounded (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (h : 2*q*(d.divisors.card + 2) ≤ d.totient) :
    d.totient ≤ 2*q*((d/q)*d.totient/d - d.divisors.card) := by
  let a := d/q
  let b := a*d.totient/d
  have h₁ : d.totient ≤ q*(b+2) := by
    apply Nat.le_of_mul_le_mul_right _ hd
    have ha : d ≤ q*a + q := by
      dsimp [a]
      have := Nat.mod_add_div d q
      have := Nat.mod_lt d hq
      omega
    have hb : a*d.totient ≤ b*d + d := by
      dsimp [b]
      have := Nat.div_add_mod' (a*d.totient) d
      have := Nat.mod_lt (a*d.totient) hd
      omega
    calc
      _ ≤ d.totient * (q*a + q) := Nat.mul_le_mul_left _ ha
      _ = q*(a*d.totient + d.totient) := by ring
      _ ≤ q*(b*d + d + d) := Nat.mul_le_mul_left _ (Nat.add_le_add hb (Nat.totient_le d))
      _ = _ := by ring
  change d.totient ≤ 2*q*(b - d.divisors.card)
  rw [Nat.mul_sub]
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h h₁
  rw [mul_assoc 2 q b, mul_assoc 2 q d.divisors.card]
  rw [mul_assoc 2 q d.divisors.card, mul_assoc 2 q 2] at h
  omega

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H1_R1.H1 := by
  intro hp hc B
  obtain ⟨n, hn, hnB, hprime, hcount⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop B).and
      (hp.and hc))).exists
  obtain ⟨p, pp, ap⟩ := hprime
  obtain ⟨k,m,D,hk,he,hsize,hD⟩ := hcount p pp
  let q := n^460
  let T := n^540
  have hn' : 0 < n := hn
  have hq : 0 < q := pow_pos hn' _
  have ht : 0 < T := pow_pos hn' _
  have pos (d : ℕ) (hd : d ∈ D) : 0 < d :=
    lt_of_lt_of_le (pow_pos hn' _) (hD d hd).1.1
  refine ⟨k,q*T,T,m,D,fun d => d/q,hnB.trans hk,?_,he,?_⟩
  · intro d hd
    refine ⟨pos d hd,(hD d hd).2.1,?_⟩
    rw [← mul_assoc, mul_comm T]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self d q)
  let P := fun d : ℕ => ((Nat.primesLE (q*T)).filter (fun r => d ∣ r-1)).card
  let C := fun d : ℕ => d/q*d.totient/d - d.divisors.card
  have each (d : ℕ) (hd : d ∈ D) : T ≤ 2 * (⌊Real.log n⌋₊ + 1)^2 * (C d * P d) := by
    obtain ⟨hb,_,hex,hr⟩ := hD d hd
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      q*T ≤ d.totient * (⌊Real.log n⌋₊ + 1)^2 * P d := ap d hb hex
      _ ≤ 2*q*C d * (⌊Real.log n⌋₊ + 1)^2 * P d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (rounded d q (pos d hd) hq hr))
      _ = _ := by ring
  change T*m < ∑ d ∈ D, C d * P d
  refine Nat.lt_of_mul_lt_mul_left (a := 2 * (⌊Real.log n⌋₊ + 1)^2) ?_
  calc
    2 * (⌊Real.log n⌋₊ + 1)^2 * (T*m) = 2 * (⌊Real.log n⌋₊ + 1)^2 * m * T := by ring
    _ < D.card * T := Nat.mul_lt_mul_of_pos_right hsize ht
    _ = ∑ _d ∈ D, T := by simp
    _ ≤ ∑ d ∈ D, 2 * (⌊Real.log n⌋₊ + 1)^2 * (C d * P d) := sum_le_sum each
    _ = _ := by rw [Finset.mul_sum]

end OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R2
