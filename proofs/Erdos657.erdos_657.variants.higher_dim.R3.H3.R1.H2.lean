import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R3_H3_R1

open Finset
open scoped EuclideanGeometry Classical RealInnerProductSpace

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R3_H3_R1.H2 := by
  intro k b hb d S hS
  letI : Fact (Module.finrank ℝ (ℝ^(k + 1)) = k + 1) := ⟨by simp⟩
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k hb).repr
  let c := (d / ⟪b, b⟫) • b
  have hc : ⟪c, b⟫ = d := by
    unfold c
    rw [real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hb)]
  let g : (ℝ^k) → (ℝ^(k + 1)) := fun x => (e.symm x).val + c
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    unfold g
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact e.symm.isometry.dist_eq x y
  refine ⟨S.preimage g hg.injective.injOn, g, hg, fun _ hx => mem_preimage.mp hx, ?_⟩
  rw [card_preimage, filter_true_of_mem]
  intro x hx
  have hm : x - c ∈ (Submodule.span ℝ {b})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hS x hx, hc, sub_self]
  exact ⟨e ⟨x - c, hm⟩, by simp [g]⟩
