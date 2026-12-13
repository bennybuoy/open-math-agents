import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1

/-!
A composite orbit must grow at least quadratically. The local estimate H1
comes from retaining 1 and m / minFac m in the proper divisor sum.
H2 asks only for a single slow prefix, with no primality test on any term.
The factor 9 leaves room for the linear term in the difference of squares.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R3


/-- A large proper divisor gives a lower bound on the increment. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → ¬ m.Prime →
  ∃ d : ℕ, m ≤ d ^ 2 ∧ m + d ≤ ArithmeticFunction.sigma 1 m - 1

/-- Somewhere the orbit falls below the parabola i² / 9. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ i : ℕ, 9 * ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[i] n) < i ^ 2
lemma increment : H1 := by
  intro m hm hcomp
  let d := m / m.minFac
  have hp := (Nat.minFac_prime (show m ≠ 1 by omega)).one_lt
  have hle : m.minFac ≤ d := Nat.minFac_le_div (by omega) hcomp
  have hd : 1 < d := hp.trans_le hle
  have he : d * m.minFac = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hlt : d < m := by nlinarith
  have hsub : ({1, d} : Finset ℕ) ⊆ m.properDivisors := by
    have hmem : d ∈ m.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨⟨m.minFac, he.symm⟩, hlt⟩
    simp [Finset.insert_subset_iff, Nat.one_mem_properDivisors_iff_one_lt, hm, hmem]
  have hs := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [Finset.sum_pair hd.ne] at hs
  refine ⟨d, by nlinarith, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega


theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1.H2 := by
  intro hinc hslow n hn
  let step : ℕ → ℕ := fun m => ArithmeticFunction.sigma 1 m - 1
  change ∃ i : ℕ, (step^[i] n).Prime
  by_contra h
  push Not at h
  have lower (i : ℕ) : 300 < step^[i] n ∧ (i + 3) ^ 2 ≤ 9 * step^[i] n := by
    induction i with
    | zero =>
      simp only [Function.iterate_zero_apply]
      constructor <;> omega
    | succ i ih =>
      obtain ⟨d, hd, hstep⟩ := hinc (step^[i] n) (by have := ih.1; omega) (h i)
      change step^[i] n + d ≤ step (step^[i] n) at hstep
      have hb : i + 3 ≤ 3 * d := by
        by_contra! he
        nlinarith [ih.2, Nat.mul_self_lt_mul_self he]
      rw [Function.iterate_succ_apply']
      constructor
      · omega
      · nlinarith [ih.2]
  obtain ⟨i, hi⟩ := hslow n hn
  change 9 * step^[i] n < i ^ 2 at hi
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (Nat.le_add_right i 3) 2).trans (lower i).2)) hi

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R3
