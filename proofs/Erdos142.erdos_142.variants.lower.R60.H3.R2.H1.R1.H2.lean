import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1.H2 := by
  classical
  intro s q U hs hcover
  let A (j : Fin q) := s.filter (fun x => x ∈ U j)
  obtain ⟨x, hx⟩ := hs
  obtain ⟨i, _⟩ := hcover x hx
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => (A k).card) ⟨i, Finset.mem_univ i⟩
  refine ⟨j, A j, Finset.filter_subset _ _, fun _ hx => (Finset.mem_filter.mp hx).2, ?_⟩
  calc
    s.card ≤ (Finset.univ.biUnion A).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨k, hk⟩ := hcover y hy
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, hk⟩⟩
    _ ≤ ∑ k, (A k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin q, (A j).card := Finset.sum_le_sum hmax
    _ = q * (A j).card := by simp
