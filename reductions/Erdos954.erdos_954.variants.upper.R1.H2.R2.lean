import OMAReductions.R_Erdos954_erdos_954_variants_upper_R1

namespace OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R2

open Erdos954 Filter Finset



/-- A jump forces a lower bound on every symmetric second difference of the sum. -/
def H1 : Prop := ∀ k h : ℕ, h ≤ k →
  (h : ℝ) * ((rosen (k + 1) : ℝ) - rosen k) ≤ (∑ i ∈ range (k + h), (rosen (i + 1) : ℝ)) + (∑ i ∈ range (k - h), (rosen (i + 1) : ℝ)) - 2 * (∑ i ∈ range k, (rosen (i + 1) : ℝ))

/-- Cubic mean asymptotics with unspecified leading coefficient. -/
def H2 : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  |(∑ i ∈ range n, (rosen (i + 1) : ℝ)) - c * (n : ℝ)^3| ≤ η * (n : ℝ)^3

lemma jump_bound : H1 := by
  intro k h hk
  have block (m : ℕ) : (∑ i ∈ range (m+h), (rosen (i + 1) : ℝ)) = (∑ i ∈ range m, (rosen (i + 1) : ℝ)) + ∑ i ∈ range h, (rosen (m+i+1) : ℝ) :=
    sum_range_add _ _ _
  have left := block (k-h)
  rw [Nat.sub_add_cancel hk] at left
  have lo : ∑ i ∈ range h, (rosen (k-h+i+1) : ℝ) ≤ (h : ℝ) * rosen k := by
    simpa using (sum_le_sum (s := range h) (f := fun i => (rosen (k-h+i+1) : ℝ))
      (g := fun _ => (rosen k : ℝ)) fun i hi => by
        have := mem_range.mp hi
        exact_mod_cast R_Erdos954_erdos_954_variants_upper_R1.rosen_strictMono.monotone
          (show k-h+i+1 ≤ k by omega))
  have hi : (h : ℝ) * rosen (k+1) ≤ ∑ i ∈ range h, (rosen (k+i+1) : ℝ) := by
    simpa using (sum_le_sum (s := range h) (f := fun _ => (rosen (k+1) : ℝ))
      (g := fun i => (rosen (k+i+1) : ℝ)) fun i _ => by
        exact_mod_cast R_Erdos954_erdos_954_variants_upper_R1.rosen_strictMono.monotone
          (show k+1 ≤ k+i+1 by omega))
  linarith [block k]

/-- Take a window of width roughly d*k. The cubic term contributes 6*c*k*h². -/
theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_variants_upper_R1.H2 := by
  rintro hj ⟨c, hc, ha⟩ ε he
  let d := min (1/4 : ℝ) (ε / (24*(c+1)))
  have hd : 0 < d := by unfold d; positivity
  have ds : d ≤ 1/4 := min_le_left _ _
  have de : 24 * c * d ≤ ε := by
    have := (le_div_iff₀ (by positivity : 0 < 24*(c+1))).mp
      (show d ≤ ε / (24*(c+1)) from min_le_right _ _)
    linarith
  let η := ε*d/64
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha η (by unfold η; positivity))
  obtain ⟨M,hM⟩ := exists_nat_gt (1/d)
  refine eventually_atTop.mpr ⟨max (2*N) M, fun k hk => ?_⟩
  obtain ⟨hn,hm⟩ := max_le_iff.mp hk
  have one : 1 ≤ d * k := by
    have := (div_lt_iff₀ hd).mp (hM.trans_le (Nat.cast_le.mpr hm))
    linarith
  let h := ⌈d * k⌉₊
  have hl : d * k ≤ h := Nat.le_ceil _
  have hu : (h : ℝ) ≤ 2*d*k := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ d * k by positivity)]
  have half : 2*h ≤ k := by
    have : 2*(h : ℝ) ≤ k := by
      linarith [mul_le_mul_of_nonneg_right ds (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast this
  have err (n : ℕ) (l : N ≤ n) (u : n ≤ 2*k) :
      |(∑ i ∈ range n, (rosen (i + 1) : ℝ)) - c * (n : ℝ)^3| ≤ η * (2*(k : ℝ))^3 := by
    refine (hN n l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) ?_ _) (by unfold η; positivity))
    exact_mod_cast u
  have a := (abs_le.mp (err (k+h) (by omega) (by omega))).2
  have b := (abs_le.mp (err (k-h) (by omega) (by omega))).2
  have e := (abs_le.mp (err k (by omega) (by omega))).1
  rw [Nat.cast_add] at a
  rw [Nat.cast_sub (by omega : h ≤ k)] at b
  have curv : 6*c*k*(h : ℝ)^2 ≤ ε/2*k^2*h := by
    have v : 6*c*h ≤ ε/2*k := by
      linarith [mul_le_mul_of_nonneg_left hu hc,
        mul_le_mul_of_nonneg_right de (Nat.cast_nonneg (α := ℝ) k)]
    linarith [mul_le_mul_of_nonneg_right v (show 0 ≤ (k : ℝ)*h by positivity)]
  have rem : 4*η*(2*(k : ℝ))^3 ≤ ε/2*k^2*h := by
    unfold η
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ ε*k^2 by positivity),
      show 0 ≤ ε*d*k^3 by positivity]
  have hp : 0 < (h : ℝ) := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith [hj k h (by omega)]

end OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R2
