import OMAReductions.R_Erdos789_erdos_789_variants_sq_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_R2_H2_R1.H1 := by
  intro B k hk
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    have hb : B.Nonempty := card_pos.mp (by omega)
    let a := B.max' hb
    have ha : a ∈ B := max'_mem B hb
    let C := B.erase a
    have hc : C.card = B.card - 1 := card_erase_of_mem ha
    have hkc : k ≤ C.card := by omega
    let F := (C.powersetCard k).image (fun T => ∑ x ∈ T, x)
    obtain ⟨U, hu, eu⟩ := exists_subset_card_eq hkc
    have hf : F.Nonempty :=
      ⟨_, mem_image_of_mem _ (mem_powersetCard.mpr ⟨hu, eu⟩)⟩
    obtain ⟨T, ht, et⟩ := mem_image.mp (min'_mem F hf)
    obtain ⟨htc, htk⟩ := mem_powersetCard.mp ht
    let L := (C \ T).image (fun x => x + F.min' hf)
    let R := F.image (fun y => a + y)
    have hd : Disjoint L R := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨y, hy, e⟩ := mem_image.mp hz'
      obtain ⟨hne, hxb⟩ := mem_erase.mp (mem_sdiff.mp hx).1
      have hxa : x < a := lt_of_le_of_ne (le_max' B x hxb) hne
      exact (add_lt_add_of_lt_of_le hxa (min'_le F y hy)).ne e.symm
    have incl : L ∪ R ⊆ (B.powersetCard (k+1)).image (fun S => ∑ x ∈ S, x) := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        obtain ⟨hxc, hxt⟩ := mem_sdiff.mp hx
        refine mem_image.mpr ⟨insert x T, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact insert_subset (mem_erase.mp hxc).2 (htc.trans (erase_subset _ _))
        · rw [card_insert_of_notMem hxt, htk]
        · rw [sum_insert hxt, et]
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
        obtain ⟨S, hs, rfl⟩ := mem_image.mp hy
        obtain ⟨hsc, hsk⟩ := mem_powersetCard.mp hs
        have has : a ∉ S := fun h => (mem_erase.mp (hsc h)).1 rfl
        refine mem_image.mpr ⟨insert a S, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact insert_subset ha (hsc.trans (erase_subset _ _))
        · rw [card_insert_of_notMem has, hsk]
        · rw [sum_insert has]
    have hl : L.card = C.card - k := by
      unfold L
      rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h),
        card_sdiff_of_subset htc, htk]
    have hr : R.card = F.card :=
      card_image_of_injective _ (fun _ _ h => add_left_cancel h)
    apply le_trans _ (card_le_card incl)
    rw [card_union_of_disjoint hd, hl, hr, Nat.succ_mul,
      show B.card - (k+1) = C.card - k by omega, add_comm]
    exact Nat.add_le_add_left (ih C hkc) _
