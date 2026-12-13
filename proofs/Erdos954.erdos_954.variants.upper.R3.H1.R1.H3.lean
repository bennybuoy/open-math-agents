import OMAReductions.R_Erdos954_erdos_954_variants_upper_R3_H1_R1

/-! Compare the triangle with a semicircle by replacing one coordinate at a time. -/

open MeasureTheory
open scoped NNReal ENNReal

theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R3_H1_R1.H3 := by
  intro μ
  dsimp only
  intro fin x h
  let c := Real.sqrt (8 / Real.pi)
  let k := c * Real.sqrt x
  let ν : Measure ℝ := volume.restrict (Set.Icc (-1) 1)
  let S := {p : ℝ≥0 × ℝ | (p.1 : ℝ) + x * p.2 ^ 2 ≤ x}
  let T := {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have ht : MeasurableSet T := measurableSet_le (by fun_prop) (by fun_prop)
  have hk : 0 ≤ k := by unfold k c; positivity
  have bound (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ x) :
      μ {y : ℝ≥0 | (y : ℝ) ≤ a} ≤ ENNReal.ofReal (c * Real.sqrt a) := by
    let t : ℝ≥0 := ⟨a, ha⟩
    change μ (Set.Iic t) ≤ _
    have hf : μ (Set.Iic t) ≠ ∞ := by
      rw [← Set.Icc_bot]
      exact isCompact_Icc.measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal (h t hb)
  have first : (μ.prod μ) T ≤ ENNReal.ofReal (k / 2) * (μ.prod ν) S := by
    rw [Measure.prod_apply ht, Measure.prod_apply hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    by_cases hy : y ≤ x
    · have hy' : (y : ℝ) ≤ x := hy
      let r := Real.sqrt (((x : ℝ) - y) / x)
      have hr : (x : ℝ) * r ^ 2 = (x : ℝ) - y := by
        unfold r
        rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hy') (NNReal.coe_nonneg x))]
        rcases (NNReal.coe_nonneg x).eq_or_lt with hx | hx
        · have e := le_antisymm (hy'.trans hx.ge) (NNReal.coe_nonneg y)
          rw [e, ← hx]; norm_num
        · field_simp
      have h1 : r ≤ 1 := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by norm_num, ?_⟩
        rw [one_pow]
        rcases (NNReal.coe_nonneg x).eq_or_lt with hx | hx
        · rw [← hx]; simp
        exact (div_le_iff₀ hx).mpr (by simp)
      have sub : Set.Icc (-r) r ⊆ Prod.mk y ⁻¹' S ∩ Set.Icc (-1 : ℝ) 1 := by
        intro u hu
        have hu' := abs_le.mpr hu
        refine ⟨?_, abs_le.mp (hu'.trans h1)⟩
        change (y : ℝ) + x * u ^ 2 ≤ x
        have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu' 2) (NNReal.coe_nonneg x)
        rw [sq_abs, hr] at e
        linarith
      have eq : c * Real.sqrt ((x : ℝ) - y) = k / 2 * (r - -r) := by
        have e : Real.sqrt ((x : ℝ) - y) = Real.sqrt x * r := by
          conv => lhs; rw [← hr, Real.sqrt_mul (NNReal.coe_nonneg x), Real.sqrt_sq (show 0 ≤ r from Real.sqrt_nonneg _)]
        rw [e]; unfold k; ring
      refine le_trans (measure_mono ?_) ((bound ((x : ℝ) - y) (sub_nonneg.mpr hy')
        (sub_le_self _ (NNReal.coe_nonneg y))).trans ?_)
      · intro z hz
        change y + z ≤ x at hz
        exact le_sub_iff_add_le'.mpr (show (y : ℝ) + z ≤ x from hz)
      · rw [eq, ENNReal.ofReal_mul (by positivity), ← Real.volume_Icc]
        unfold ν
        dsimp only
        rw [Measure.restrict_apply (hs.preimage (show Measurable (Prod.mk y : ℝ → ℝ≥0 × ℝ) by fun_prop))]
        exact mul_le_mul_right (measure_mono sub) _
    · have e : Prod.mk y ⁻¹' T = ∅ := Set.eq_empty_of_forall_notMem fun z hz =>
        hy (le_self_add.trans (show y + z ≤ x from hz))
      simp [e]
  let f := fun u : ℝ => Real.sqrt (1 - u ^ 2)
  have second : (μ.prod ν) S ≤ ENNReal.ofReal k * ENNReal.ofReal (Real.pi / 2) := by
    have hi : ∫ u, f u ∂ν = Real.pi / 2 := by
      unfold ν f
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact integral_sqrt_one_sub_sq
    have hf : Integrable f ν := (show Continuous f by unfold f; fun_prop).integrableOn_Icc
    rw [Measure.prod_apply_symm hs, ← hi, ofReal_integral_eq_lintegral_ofReal hf
      (ae_of_all _ fun u => Real.sqrt_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))] with u hu
    have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have e : c * Real.sqrt ((x : ℝ) * (1 - u ^ 2)) = k * f u := by
      rw [Real.sqrt_mul (NNReal.coe_nonneg x)]; exact (mul_assoc _ _ _).symm
    rw [← ENNReal.ofReal_mul hk, ← e]
    refine le_trans (measure_mono ?_) (bound _ (mul_nonneg (NNReal.coe_nonneg x) (sub_nonneg.mpr hsq))
      (mul_le_of_le_one_right (NNReal.coe_nonneg x) (sub_le_self _ (sq_nonneg u))))
    intro y hy
    change (y : ℝ) + x * u ^ 2 ≤ x at hy
    change (y : ℝ) ≤ _
    linarith
  have total := first.trans (mul_le_mul_right second _)
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity)] at total
  apply div_le_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top total).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold k c
  have hp := Real.pi_pos
  apply le_of_eq
  calc
    _ = Real.sqrt (8 / Real.pi) ^ 2 * Real.sqrt x ^ 2 * Real.pi / 4 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (NNReal.coe_nonneg x)]; field_simp <;> ring
