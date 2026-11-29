import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2
import Mathlib.LinearAlgebra.CrossProduct

open Matrix

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H2 := by
  rintro u v a b hv hb huv hab ⟨hau, hav, hbu, hbv⟩
  let w := crossProduct b a
  have hw : w ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hb).mpr (by intro t; exact fun h => hab t (by first | exact h | exact h.symm)))
  have parallel (x : Fin 3 → ℝ)
      (ha : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 = 0)
      (hbx : b 0 * x 0 + b 1 * x 1 + b 2 * x 2 = 0) :
      ∃ t : ℝ, x = t • w := by
    have da : a ⬝ᵥ x = 0 := by simpa [dotProduct, Fin.sum_univ_three, add_assoc] using ha
    have db : b ⬝ᵥ x = 0 := by simpa [dotProduct, Fin.sum_univ_three, add_assoc] using hbx
    have hcross : crossProduct w x = 0 := by
      simp [w, cross_cross_eq_smul_sub_smul, da, db]
    by_contra! h
    apply (crossProduct_ne_zero_iff_linearIndependent.mpr
      ((LinearIndependent.pair_iff' hw).mpr (by intro t; exact fun e => h t (by first | exact e | exact e.symm)))) hcross
  obtain ⟨r, hr⟩ := parallel u hau hbu
  obtain ⟨s, hs⟩ := parallel v hav hbv
  have hsn : s ≠ 0 := by
    rintro rfl
    exact hv (by simpa using hs)
  apply huv (r / s)
  rw [hs, smul_smul, div_mul_cancel₀ _ hsn, hr]
