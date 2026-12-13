import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1_H2_R1

open Polynomial Filter

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_ii_R1_H2_R1.H3 := by
  intro g hd
  have hg : g ≠ 0 := by
    rintro rfl
    simp at hd
  have hc : 1 ≤ |g.leadingCoeff| := by
    exact Int.add_one_le_of_lt (abs_pos.mpr (leadingCoeff_ne_zero.mpr hg))
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have h := (g.map f).isEquivalent_atTop_lead.symm.isLittleO.bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨T, fun t ht => ?_⟩
  have hb := hT t ht
  simp only [Pi.sub_apply, one_mul, leadingCoeff_map_of_injective hf,
    natDegree_map_eq_of_injective hf] at hb
  have he : (g.map f).eval (t : ℝ) = ((g.eval (t : ℤ) : ℤ) : ℝ) := by
    simpa [f] using (eval_map_apply (p := g) (f := f) (t : ℤ))
  rw [he] at hb
  have ha := (norm_sub_norm_le _ _).trans hb
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),
    f, Int.coe_castRingHom] at ha
  have hc' : (1 : ℝ) ≤ |(g.leadingCoeff : ℝ)| := by exact_mod_cast hc
  have hr : (t : ℝ) ^ g.natDegree ≤ 2 * |((g.eval (t : ℤ) : ℤ) : ℝ)| := by
    linarith [le_mul_of_one_le_left (show 0 ≤ (t : ℝ) ^ g.natDegree by positivity) hc']
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_natAbs]
  exact_mod_cast hr
