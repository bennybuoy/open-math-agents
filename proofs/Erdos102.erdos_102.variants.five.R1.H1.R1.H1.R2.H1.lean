import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R2

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R2.H1 := by
  intro L M hL hM hLM x y hxL hxM hyL hyM
  by_contra hxy
  have span_eq (N : AffineSubspace ℝ ℝ²) (hN : IsLine N) (hx : x ∈ N) (hy : y ∈ N) :
      Submodule.span ℝ {x -ᵥ y} = N.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (AffineSubspace.vsub_mem_direction hx hy))
    · exact (finrank_span_singleton (vsub_ne_zero.mpr hxy)).trans (Eq.symm hN)
  apply hLM
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hxL hxM).mpr
    ((span_eq L hL hxL hyL).symm.trans (span_eq M hM hxM hyM))
