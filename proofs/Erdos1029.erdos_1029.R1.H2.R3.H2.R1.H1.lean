import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R1.H1 := by
  classical
  intro n P hzero hbound
  let packs := Finset.univ.filter fun F : Finset (Finset (Fin (2 * n))) =>
    (∀ T ∈ F, P T) ∧ (∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U)
  have hempty : ∅ ∈ packs := by simp [packs]
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image packs Finset.card ⟨∅, hempty⟩
  obtain ⟨hp, hd⟩ := (Finset.mem_filter.mp hF).2
  let C := (F.biUnion id)ᶜ
  have hc : Fintype.card (Fin n) ≤ Fintype.card ↥C := by
    have h := hbound F hp hd
    simp only [Fintype.card_fin, Fintype.card_coe, C, Finset.card_compl]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin n ↪ Fin (2 * n) := g.trans (Function.Embedding.subtype _)
  refine ⟨f, ?_⟩
  intro S hs
  let T := S.map f
  have hdis : ∀ U ∈ F, Disjoint T U := by
    intro U hu
    apply Finset.disjoint_left.mpr
    intro x hx hxu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_compl.mp (g i).property) (Finset.mem_biUnion.mpr ⟨U, hu, hxu⟩)
  have hout : T ∉ F := by
    intro ht
    have he : T = ∅ := disjoint_self.mp (hdis T ht)
    exact hzero (he ▸ (show P T from hs) : P ∅)
  have hins : insert T F ∈ packs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro U hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hs
      · exact hp U hu
    · intro U hu V hv hne
      rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (hne rfl).elim
      · exact hdis _ hv
      · exact (hdis _ hu).symm
      · exact hd U hu V hv hne
  have h := hmax _ hins
  rw [Finset.card_insert_of_notMem hout] at h
  omega
