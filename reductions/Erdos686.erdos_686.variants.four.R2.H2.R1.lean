import OMAReductions.R_Erdos686_erdos_686_variants_four_R2

/-!
Write A for the lower binomial coefficient and T for the number of
k-subsets meeting the d new points. A common divisor of A and T
exceeding T/4 suffices once T > 2A. Indeed, a proper divisor of A
is at most A/2. This separates growth from the arithmetic search,
which allows any of three possible positive cofactors of T.
-/

namespace OMA.R_Erdos686_erdos_686_variants_four_R2_H2_R1

private theorem decompose (n k d : ℕ) :
    (n+d+k).choose k = (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0),
      (n+k).choose ij.1 * d.choose ij.2) + (n+k).choose k := by
  rw [show n+d+k = n+k+d by omega, Nat.add_choose_eq]
  have hm : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
  rw [← Finset.sum_erase_add _ _ hm]
  simp

private theorem large_divisor (a t : ℕ) (ha : 0 < a)
    (hl : 2*a < t) (hu : t < 4 * Nat.gcd a t) : a ∣ t := by
  have he : a = Nat.gcd a t := by
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left a t
    have hq1 : q = 1 := by
      by_contra hn
      have hq2 : 2 ≤ q := by
        by_cases hz : q = 0
        · simp [hz] at hq
          omega
        omega
      have := Nat.mul_le_mul_left (Nat.gcd a t) hq2
      omega
    simpa [hq1] using hq
  exact he.symm ▸ Nat.gcd_dvd_right a t

/-- More than two thirds of the upper subsets meet the new points. -/
def H1 : Prop :=
  ∀ k d : ℕ, 5 ≤ k → k ≤ d →
    let n := ⌈(d : ℝ) / ((4 : ℝ) ^ (1 / (k : ℝ)) - 1) - ((k : ℝ) + 1) / 2⌉₊
    2 * (n+k).choose k < (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0),
      (n+k).choose ij.1 * d.choose ij.2)

/-- Search for a gain with a common divisor larger than a quarter of it. -/
def H2 : Prop :=
  ∃ k d : ℕ, 5 ≤ k ∧ k ≤ d ∧
    let n := ⌈(d : ℝ) / ((4 : ℝ) ^ (1 / (k : ℝ)) - 1) - ((k : ℝ) + 1) / 2⌉₊
    let t := ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0),
      (n+k).choose ij.1 * d.choose ij.2
    t < 4 * Nat.gcd ((n+k).choose k) t

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_four_R2.H2 := by
  intro hg ⟨k, d, hk, hd, hu⟩
  let n := ⌈(d : ℝ) / ((4 : ℝ) ^ (1 / (k : ℝ)) - 1) - ((k : ℝ) + 1) / 2⌉₊
  have ha : 0 < (n+k).choose k := Nat.choose_pos (by omega)
  have hb : 0 < (n+d+k).choose k := Nat.choose_pos (by omega)
  have hdvd : (n+k).choose k ∣ (n+d+k).choose k := by
    rw [decompose]
    exact dvd_add (large_divisor _ _ ha (hg k d hk hd) hu) (dvd_refl _)
  refine ⟨k, d, hk, hd, ?_⟩
  intro _ p _ hp
  have h := (Nat.factorization_le_iff_dvd ha.ne' hb.ne').mpr hdvd p
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _),
      Nat.factorization_choose' hp (Nat.lt_succ_self _)] at h
  exact h

end OMA.R_Erdos686_erdos_686_variants_four_R2_H2_R1
