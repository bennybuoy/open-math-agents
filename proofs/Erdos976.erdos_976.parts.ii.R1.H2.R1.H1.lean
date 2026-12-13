import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1_H2_R1

open Polynomial

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_ii_R1_H2_R1.H1 := by
  intro f hf hd
  let c := f.eval 0
  have hc : c ≠ 0 := hf.not_isRoot_of_natDegree_ne_one (by omega)
  let a := c.natAbs
  have ha : 0 < a := Int.natAbs_pos.mpr hc
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  -- The constant term and every rescaled positive-degree term are multiples of c.
  have hdiv : C c ∣ f.comp (C (a : ℤ) * X) := by
    obtain ⟨q, hq⟩ : X ∣ f - C c := X_dvd_iff.mpr (by simp [coeff_zero_eq_eval_zero, c])
    have hca : c ∣ (a : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    rw [sub_eq_iff_eq_add.mp hq, add_comp, mul_comp, X_comp, C_comp]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (map_dvd C hca) _) _) dvd_rfl
  obtain ⟨g, hg⟩ := hdiv
  have hg0 : g.eval 0 = 1 := by
    have h := congrArg (eval (0 : ℤ)) hg
    simp only [eval_comp, eval_mul, eval_C, eval_X, mul_zero] at h
    exact mul_left_cancel₀ hc (h.symm.trans (mul_one c).symm)
  have hprim : g.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    rintro r ⟨q, hq⟩
    rw [hq, eval_mul, eval_C] at hg0
    exact isUnit_of_dvd_one ⟨_, hg0.symm⟩
  refine ⟨g, a, 0, c, ha, ?_, ?_, ?_, ?_⟩
  · apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
    have hi := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hf.isPrimitive (by omega))).mp hf
    have hu : IsUnit (C (c : ℚ) : ℚ[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hc))
    apply (irreducible_isUnit_mul hu).mp
    have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) hg
    simp only [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X,
      Int.coe_castRingHom, Int.cast_natCast] at hm
    rw [← hm]
    have hne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    let e := algEquivOfCompEqX (C (a : ℚ) * X) (C (a : ℚ)⁻¹ * X)
      (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]; simp [hne])
      (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]; simp [hne])
    rw [comp_eq_aeval]
    exact hi.map e.toMulEquiv
  · have h := congrArg natDegree hg
    rwa [natDegree_comp, natDegree_C_mul_X _ ha', mul_one, natDegree_C_mul hc,
      eq_comm] at h
  · intro p hp
    refine ⟨0, ?_⟩
    rw [Nat.cast_zero, hg0]
    exact fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h))
  · intro t
    have h := congrArg (eval (t : ℤ)) hg
    simpa [eval_comp] using h
