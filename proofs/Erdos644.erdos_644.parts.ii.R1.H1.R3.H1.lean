import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R3

open Erdos644

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R3.H1 := by
  classical
  intro r hr k l hkl
  apply Nat.cast_le.mpr
  refine ENat.toNat_le_toNat ?_ (transversalBound_lt_top l r hr).ne
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf fun b => le_iInf fun hb => iInf_le_of_le b (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  have nonempty (e : Finset V) (he : e ∈ F) : e.Nonempty := by
    obtain ⟨S, _, hit⟩ := hl {e} (by simpa using he) (by simp; omega)
    obtain ⟨x, _, hx⟩ := hit e (by simp)
    exact ⟨x, hx⟩
  let W := V ⊕ (V × Fin (l - k))
  let proj : W → V := Sum.elim id Prod.fst
  let pad (e : F) : Finset W :=
    e.val.disjSum ({(nonempty e.val e.property).choose} ×ˢ Finset.univ)
  have uniform : ∀ d ∈ Set.range pad, d.card = l := by
    rintro _ ⟨e, rfl⟩
    unfold pad
    rw [Finset.card_disjSum, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_univ, Fintype.card_fin, hu e.val e.property]
    omega
  have localHit : ∀ E : Finset (Finset W), (↑E : Set _) ⊆ Set.range pad →
      E.card ≤ r → (E : Set (Finset W)).HasFiniteTransversal 2 := by
    intro E hE hc
    have sub : (↑(E.image Finset.toLeft) : Set _) ⊆ F := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a, rfl⟩ := hE hd
      simpa [pad] using a.property
    obtain ⟨S, hs, hit⟩ := hl _ sub (Finset.card_image_le.trans hc)
    refine ⟨S.image Sum.inl, Finset.card_image_le.trans hs, ?_⟩
    intro d hd
    obtain ⟨x, hx, hxd⟩ := hit d.toLeft (Finset.mem_image_of_mem _ hd)
    exact ⟨Sum.inl x, Finset.mem_image_of_mem _ hx, Finset.mem_toLeft.mp hxd⟩
  obtain ⟨T, ht, hit⟩ := hb W (Set.range pad) uniform localHit
  refine ⟨T.image proj, Finset.card_image_le.trans ht, ?_⟩
  intro e he
  obtain ⟨x, hx, hxe⟩ := hit (pad ⟨e, he⟩) ⟨_, rfl⟩
  refine ⟨proj x, Finset.mem_image_of_mem _ hx, ?_⟩
  cases x with
  | inl v => exact Finset.inl_mem_disjSum.mp hxe
  | inr p =>
    have hp : p.1 = (nonempty e he).choose :=
      Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hxe)).1
    change p.1 ∈ e
    rw [hp]
    exact (nonempty e he).choose_spec
