import OMAReductions.R_Erdos813_erdos_813_variants_upper_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R1_H2_R1.H2 := by
  classical
  intro n B hB
  let A := B.filter Finset.Nonempty
  have inhabited : ∀ T : ↥A, T.val.Nonempty := fun T =>
    (Finset.mem_filter.mp T.property).2
  let pick : ↥A → Fin (2 * n) := fun T => (inhabited T).choose
  let D := Finset.univ.image pick
  have hD : D.card ≤ n := by
    calc
      D.card ≤ (Finset.univ : Finset ↥A).card := Finset.card_image_le
      _ = A.card := by simp
      _ ≤ B.card := Finset.card_filter_le _ _
      _ ≤ n := hB
  have room : Fintype.card (Fin n) ≤ Fintype.card ↥(Dᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  let f := e.trans (Function.Embedding.subtype fun x => x ∈ Dᶜ)
  refine ⟨f, ?_⟩
  intro S hS hmem
  let T : ↥A := ⟨S.map f, Finset.mem_filter.mpr ⟨hmem, hS.map⟩⟩
  have hp : pick T ∈ S.map f := (inhabited T).choose_spec
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hp
  apply (Finset.mem_compl.mp (e x).property)
  exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hx.symm⟩
