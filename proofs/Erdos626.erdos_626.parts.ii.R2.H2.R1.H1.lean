import OMAReductions.R_Erdos626_erdos_626_parts_ii_R2_H2_R1

open SimpleGraph Erdos626

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R2_H2_R1.H1 := by
  intro m _ _ i j hi hij
  have bound (n c : ℕ) (G : SimpleGraph (Fin n)) (hg : (m : ℕ∞) < G.egirth)
      (hc : G.chromaticNumber = c) : c ≤ h m n := by
    unfold h
    refine le_csSup ⟨n, ?_⟩ ⟨G, hg, hc⟩
    rintro d ⟨D, -, hd⟩
    have hu := D.chromaticNumber_le_card
    rw [hd, Fintype.card_fin] at hu
    exact_mod_cast hu
  constructor
  · letI : NeZero i := ⟨by omega⟩
    exact bound i 1 ⊥ (by simp) (by simp [chromaticNumber_bot])
  unfold h
  apply csSup_le'
  rintro c ⟨G, hg, hc⟩
  let f : Fin i ↪ Fin j := Fin.castLEEmb hij
  let D := G.map f
  let e : G ↪g D := Embedding.map f G
  have hd : (m : ℕ∞) < D.egirth := by
    apply hg.trans_le
    rw [e.isoInduceRange.egirth_eq]
    apply le_egirth.mpr
    intro a w hw
    have hs : ∀ x ∈ w.support, x ∈ Set.range e := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil).mp hx
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxz
      obtain ⟨u, v, _, hu, _⟩ := (map_adj f G x y).mp (w.adj_of_mem_edges hz)
      exact ⟨u, hu⟩
    have cy : (w.induce (Set.range e) hs).IsCycle := by
      apply Walk.IsCycle.of_map (f := (Embedding.induce (Set.range e)).toHom)
      simpa using hw
    have len := Walk.length_map (f := (Embedding.induce (Set.range e)).toHom)
      (p := w.induce (Set.range e) hs)
    rw [Walk.map_induce] at len
    have hl : w.length = (w.induce (Set.range e) hs).length := len
    rw [hl]
    exact egirth_le_length cy
  have ht : D.chromaticNumber ≠ ⊤ :=
    (D.chromaticNumber_le_card.trans_lt (by simp)).ne
  have eq := (ENat.natCast_toNat ht).symm
  apply le_trans _ (bound j _ D hd eq)
  have le := chromaticNumber_mono_of_hom e.toHom
  rw [hc, eq] at le
  exact_mod_cast le
