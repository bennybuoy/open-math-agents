import OMAReductions.R_Erdos967_erdos_967_variants_finite_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos967_erdos_967_variants_finite_R1_H1_R1.H1 := by
  intro K L n h hn x hx ht
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul K L :=
    (faithfulSMul_iff_algebraMap_injective K L).mpr (algebraMap K L).injective
  haveI : Algebra.Transcendental K L :=
    ⟨⟨⟨x, hx⟩, fun ha => ht (ha.algHom (IsScalarTower.toAlgHom K L ℂ))⟩⟩
  rw [Nat.cast_add, Nat.cast_one, ← hn]
  exact (add_le_add le_rfl (Cardinal.one_le_iff_pos.mpr (trdeg_pos K L))).trans
    (trdeg_add_le (S := K))
