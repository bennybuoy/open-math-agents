import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1.H1 := by
  rintro m j n hj x ⟨G, hg, bad⟩
  let f : Fin j ↪ Fin n := ⟨Fin.castLE hj, Fin.castLE_injective hj⟩
  let g := SimpleGraph.Embedding.map f G
  refine ⟨G.map f, hg.trans_le ?_, ?_⟩
  · apply le_egirth.mpr
    intro a w hw
    have hs : ∀ v ∈ w.support, v ∈ Set.range g := by
      intro v hv
      obtain ⟨e, he, hv'⟩ :=
        (Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil).mp hv
      rw [← Sym2.other_spec hv'] at he
      obtain ⟨u, _, _, hu, _⟩ := (map_adj f G _ _).mp (w.adj_of_mem_edges he)
      exact ⟨u, hu⟩
    have hc : (w.induce (Set.range g) hs).IsCycle := by
      apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
      simpa using hw
    have hl := congrArg Walk.length (Walk.map_induce (s := Set.range g) w hs)
    rw [Walk.length_map] at hl
    refine g.isoInduceRange.egirth_eq.le.trans ((egirth_le_length hc).trans ?_)
    exact le_of_eq (congrArg (fun t : ℕ => (t : ℕ∞)) hl)
  · rintro k hk ⟨c, hc⟩
    exact bad k hk ⟨c ∘ g, fun u v h => hc _ _ (g.map_rel_iff.mpr h)⟩
