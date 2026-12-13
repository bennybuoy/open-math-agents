import OMAReductions.R_Erdos517_erdos_517_R1

namespace OMA.R_Erdos517_erdos_517_R1_H2_R1

open Filter MeasureTheory

/-- General analytic step. Beyond the last preimage, Jensen's formula makes the
limiting logarithmic mean affine in t. On each such fixed circle the translated
series is bounded away from zero, so uniform convergence transfers an upper
bound to all sufficiently long truncations. The cutoff may depend on t. -/
def H1 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ}, StrictMono n →
    (∀ x : ℂ, HasSum (fun j => a j * x ^ n j) (f x)) →
    ∀ w : ℂ, {x : ℂ | f x = w}.Finite →
    ∃ d : ℕ, ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      Real.circleAverage (fun x : ℂ => Real.log ‖(∑ j ∈ Finset.range N, a j * x ^ n j) - w‖)
        0 (Real.exp t) ≤ C + (d : ℝ) * t

/-- Sparse polynomial estimate. For each fixed nonconstant term, on arbitrarily
large circles there are arbitrarily long sections whose geometric mean after
translation is at least the modulus of that term. Only coefficient data enter. -/
def H2 : Prop :=
  ∀ {n : ℕ → ℕ} {a : ℕ → ℂ}, HasFabryGaps n →
    ¬ Summable (fun j => (n j : ℝ)⁻¹) →
    (∀ j, a j ≠ 0) → (∀ x : ℂ, Summable (fun j => a j * x ^ n j)) →
    ∀ (w : ℂ) (k : ℕ), 0 < n k →
    ∃ᶠ t : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      Real.log ‖a k‖ + (n k : ℝ) * t ≤ Real.circleAverage (fun x : ℂ => Real.log ‖(∑ j ∈ Finset.range N, a j * x ^ n j) - w‖)
        0 (Real.exp t)

theorem main : H1 → H2 → OMA.R_Erdos517_erdos_517_R1.H2 := by
  intro upper lower f n hn hs a ha hf w hfin
  obtain ⟨d, C, hub⟩ := upper hn.1 hf w hfin
  let k := d + 1
  have hk : d + 1 ≤ n k := hn.1.id_le k
  have hreal : (d : ℝ) + 1 ≤ n k := by exact_mod_cast hk
  have hl := lower hn hs ha (fun x => (hf x).summable) w k (by omega)
  have ht : ∀ᶠ t : ℕ in atTop, C - Real.log ‖a k‖ < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨t, hlow, hu, ht'⟩ := (hl.and_eventually (hub.and ht)).exists
  obtain ⟨N, hN, hupper⟩ := (hlow.and_eventually hu).exists
  linarith [mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg (α := ℝ) t)]

end OMA.R_Erdos517_erdos_517_R1_H2_R1
