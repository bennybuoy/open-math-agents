import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2

open Finset

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2.H2 := by
  classical
  intro P L d t ht blocks
  -- Each additional slot either stays empty or inserts one element of P.
  have cover : ∀ k : ℕ, ∃ R : Finset (Finset ℕ),
      R.card ≤ (P.card + 1) ^ k ∧ ∀ U : Finset ℕ, U ⊆ P → U.card ≤ k → U ∈ R := by
    intro k
    induction k with
    | zero =>
      refine ⟨{∅}, by simp, fun U _ h => ?_⟩
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero h))
    | succ k ih =>
      obtain ⟨R, hR, memR⟩ := ih
      let g : Finset ℕ × ℕ → Finset ℕ := fun x => insert x.2 x.1
      refine ⟨((R ×ˢ P).image g) ∪ R, ?_, ?_⟩
      · apply (card_union_le _ _).trans
        apply (Nat.add_le_add_right card_image_le _).trans
        rw [card_product, pow_succ, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hR) hR
      intro U hU hu
      rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact mem_union_right _ (memR _ hU (by simp))
      · apply mem_union_left _
        refine mem_image.mpr ⟨(U.erase a, a), mem_product.mpr
          ⟨memR _ ((erase_subset _ _).trans hU) ?_, hU ha⟩, insert_erase ha⟩
        rw [card_erase_of_mem ha]
        omega
  obtain ⟨R, hR, memR⟩ := cover d
  let good := fun U : Finset ℕ => (∏ p ∈ U, p) ≡ 1 [MOD L]
  let F := P.powerset.filter (fun U => 2 ≤ U.card ∧ U.card ≤ t ∧ good U)
  refine ⟨F, ?_, fun U h => ⟨mem_powerset.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩⟩
  let joinSets : Finset ℕ × Finset ℕ → Finset ℕ := fun x => x.1 ∪ x.2
  have sub : P.powersetCard t ⊆ (F ×ˢ R).image joinSets := by
    intro S hS
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
    -- A largest product-one subset leaves no room for another block.
    have ne : (S.powerset.filter good).Nonempty :=
      ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by unfold good; rw [prod_empty]⟩⟩
    obtain ⟨U, hu, maximal⟩ := exists_max_image _ card ne
    obtain ⟨huS, gu⟩ := mem_filter.mp hu
    have hUS := mem_powerset.mp huS
    have remSub : S \ U ⊆ P := sdiff_subset.trans hs
    have small : (S \ U).card ≤ d := by
      by_contra! h
      obtain ⟨T, hT, neT, gt⟩ := blocks _ remSub h
      have dis : Disjoint U T := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hT hb)).2 ha
      have big := maximal (U ∪ T) (mem_filter.mpr
        ⟨mem_powerset.mpr (union_subset hUS (hT.trans sdiff_subset)), by
          unfold good at gu ⊢
          rw [prod_union dis]
          simpa only [mul_one] using gu.mul gt⟩)
      rw [card_union_of_disjoint dis] at big
      have := card_pos.mpr neT
      omega
    have sizes := card_sdiff_add_card_eq_card hUS
    have hUF : U ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (hUS.trans hs), by omega, by omega, gu⟩
    exact mem_image.mpr ⟨(U, S \ U), mem_product.mpr ⟨hUF, memR _ remSub small⟩,
      union_sdiff_of_subset hUS⟩
  have count := (card_le_card sub).trans card_image_le
  rw [card_powersetCard, card_product] at count
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm]
  exact count.trans (Nat.mul_le_mul_left _ hR)
