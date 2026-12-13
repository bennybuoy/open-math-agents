import OMAReductions.R_Erdos733_erdos_733_variants_limit_exists_R1_H2_R1

open Erdos733 EuclideanGeometry

private theorem lines_bound (P : Finset ℝ²) :
    ∃ L : Finset Line, (∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) ∧
      L.card ≤ P.card * P.card := by
  classical
  let S := (P ×ˢ P).image fun q => affineSpan ℝ ({q.1, q.2} : Set ℝ²)
  have h (l : Line) (hl : 2 ≤ lineCount P l) : l.val ∈ S := by
    unfold lineCount at hl
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hl
    obtain ⟨haP, hal⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbP, hbl⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨haP,hbP⟩, ?_⟩
    have le : affineSpan ℝ ({a,b} : Set ℝ²) ≤ l.val :=
      affineSpan_le.mpr (Set.insert_subset hal (Set.singleton_subset_iff.mpr hbl))
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨a, left_mem_affineSpan_pair ℝ a b⟩ le
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le le)
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
    exact l.property.2.symm
  have hf : {l : Line | 2 ≤ lineCount P l}.Finite :=
    (S.finite_toSet.preimage (f := fun l : Line => l.val) Subtype.val_injective.injOn).subset
      (fun l hl => h l hl)
  refine ⟨hf.toFinset, fun l => by simp, ?_⟩
  rw [← Finset.card_image_of_injective _ (Subtype.val_injective (p := fun l : AffineSubspace ℝ ℝ² =>
    (l : Set ℝ²).Nonempty ∧ IsLine l))]
  apply le_trans (b := S.card)
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    exact h l (hf.mem_toFinset.mp hl)
  · exact Finset.card_image_le.trans (by rw [Finset.card_product])

theorem OMA.solution : OMA.R_Erdos733_erdos_733_variants_limit_exists_R1_H2_R1.H1 := by
  classical
  suffices hp : ∀ k : ℕ, 0 < (allLinesSequences k).ncard by
    intro n
    exact_mod_cast (show 1 ≤ (allLinesSequences (n*n)).ncard from hp _)
  intro k
  have hf : (allLinesSequences k).Finite := by
    apply ((List.finite_length_le (Fin (k+1)) (k*k)).image
      (fun xs => xs.map Fin.val)).subset
    rintro _ ⟨P, rfl, L, hL, rfl⟩
    obtain ⟨M, hM, hm⟩ := lines_bound P
    have he : L = M := Finset.ext fun l => (hL l).trans (hM l).symm
    subst M
    let xs := lineSizeSequence P L
    have bound (x : ℕ) (hx : x ∈ xs) : x ≤ P.card := by
      unfold xs lineSizeSequence lineSizeMultiset at hx
      rw [Multiset.mem_sort] at hx
      obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Finset.card_filter_le _ _
    refine ⟨xs.attach.map (fun x => ⟨x.val, Nat.lt_succ_of_le (bound _ x.property)⟩), ?_, ?_⟩
    · simpa [xs, lineSizeSequence, lineSizeMultiset] using hm
    · simp [List.map_map, Function.comp_def, xs]
  apply (Set.ncard_pos hf).mpr
  obtain ⟨P, _, hp⟩ := (Set.infinite_univ (α := ℝ²)).exists_subset_card_eq k
  obtain ⟨L, hL, _⟩ := lines_bound P
  exact ⟨_, P, hp, L, hL, rfl⟩
