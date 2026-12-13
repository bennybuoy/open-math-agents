import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R3_H2_R1.H1 := by
  classical
  intro n F hcard hne
  let pick : ↥F → Fin (2 * n) := fun T => (hne T.val T.property).choose
  let deleted := F.attach.image pick
  have hdel : deleted.card ≤ n :=
    Finset.card_image_le.trans (by simpa using hcard)
  have hsize : Fintype.card (Fin n) ≤ Fintype.card ↥(deletedᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsize
  refine ⟨e.trans (Function.Embedding.subtype _), ?_⟩
  intro T ht hsub
  let t : ↥F := ⟨T, ht⟩
  have hp : pick t ∈ T := (hne T ht).choose_spec
  have hd : pick t ∈ deleted := Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩
  obtain ⟨i, hi⟩ := hsub hp
  change (e i).val = pick t at hi
  exact Finset.mem_compl.mp (e i).property (hi.symm ▸ hd)
