import OMAReductions.R_Erdos87_erdos_87_parts_i_R2_H2_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1.H1 := by
  classical
  intro m
  -- Keep the ambient graph fixed when passing to either neighbourhood.
  let P := fun (a b : ℕ) => ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)), N ≤ s.card →
      (∃ t ⊆ s, G.IsNClique a t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique b t)
  have ramsey (a b : ℕ) : P a b := by
    induction a generalizing b with
    | zero =>
      exact ⟨0, fun _ _ _ _ => Or.inl ⟨∅, empty_subset _, by simp [IsNClique]⟩⟩
    | succ a ha =>
      induction b with
      | zero =>
        exact ⟨0, fun _ _ _ _ => Or.inr ⟨∅, empty_subset _, by simp [IsNClique]⟩⟩
      | succ b hb =>
        obtain ⟨A, hA⟩ := ha (b + 1)
        obtain ⟨B, hB⟩ := hb
        refine ⟨A + B + 1, ?_⟩
        intro n G s hs
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
        let u := s.erase x
        have hu : u ⊆ s := erase_subset _ _
        have size : u.card + 1 = s.card := card_erase_add_one hx
        by_cases h : A ≤ (u.filter (G.Adj x)).card
        · rcases hA n G _ h with ⟨t, ht, c⟩ | ⟨t, ht, c⟩
          · exact Or.inl ⟨insert x t, insert_subset hx ((ht.trans (filter_subset _ _)).trans hu),
              c.insert fun y hy => (mem_filter.mp (ht hy)).2⟩
          · exact Or.inr ⟨t, (ht.trans (filter_subset _ _)).trans hu, c⟩
        · have count := card_filter_add_card_filter_not (s := u) (G.Adj x)
          have large : B ≤ (u.filter fun y => ¬ G.Adj x y).card := by omega
          rcases hB n G _ large with ⟨t, ht, c⟩ | ⟨t, ht, c⟩
          · exact Or.inl ⟨t, (ht.trans (filter_subset _ _)).trans hu, c⟩
          · refine Or.inr ⟨insert x t, insert_subset hx ((ht.trans (filter_subset _ _)).trans hu),
              c.insert ?_⟩
            intro y hy
            obtain ⟨hyu, hxy⟩ := mem_filter.mp (ht hy)
            exact ⟨(mem_erase.mp hyu).1.symm, hxy⟩
  obtain ⟨N, hN⟩ := ramsey m m
  refine ⟨N, fun G => ?_⟩
  rw [← not_cliqueFree_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
  rcases hN N G univ (by simp) with ⟨t, _, c⟩ | ⟨t, _, c⟩
  · exact Or.inl fun h => h t c
  · exact Or.inr fun h => h t c
