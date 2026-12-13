import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1_H2_R1.H1 := by
  intro n m d G F hind sep size
  by_contra bad
  have greedy : ∀ k : ℕ, ∀ T ⊆ F, k * d < T.card →
      ∃ S : Finset (Fin m), Gᶜ.IsNClique k S ∧ ∀ y ∈ S, ∃ W ∈ T, y ∈ W := by
    intro k
    induction k with
    | zero =>
      intro T _ _
      exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      intro T sub large
      rw [Nat.succ_mul] at large
      have ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have sparse : ¬ (∀ U ∈ T, ∀ x ∈ U, d ≤ (T.filter fun W =>
          W ≠ U ∧ ∃ y ∈ W, G.Adj x y).card) := fun h => bad ⟨T, sub, ne, h⟩
      push Not at sparse
      obtain ⟨U, hu, x, hx, low⟩ := sparse
      let B := T.filter fun W => W ≠ U ∧ ∃ y ∈ W, G.Adj x y
      change B.card < d at low
      have cost : (insert U B).card ≤ d :=
        (Finset.card_insert_le _ _).trans low
      have rem : k * d < (T \ insert U B).card := by
        have := Finset.le_card_sdiff (insert U B) T
        omega
      obtain ⟨S, cl, loc⟩ := ih _ (Finset.sdiff_subset.trans sub) rem
      have safe : ∀ y ∈ S, Gᶜ.Adj x y := by
        intro y hy
        obtain ⟨W, hw, hyw⟩ := loc y hy
        obtain ⟨wt, out⟩ := Finset.mem_sdiff.mp hw
        have diff : W ≠ U := fun e => out (Finset.mem_insert.mpr (.inl e))
        refine ⟨?_, fun adj => out (Finset.mem_insert.mpr (.inr
          (Finset.mem_filter.mpr ⟨wt, diff, y, hyw, adj⟩)))⟩
        exact fun e => Finset.disjoint_left.mp (sep U (sub hu) W (sub wt) diff.symm)
          hx (e.symm ▸ hyw)
      have fresh : x ∉ S := fun h => (safe x h).ne rfl
      refine ⟨insert x S, ⟨?_, by rw [Finset.card_insert_of_notMem fresh, cl.2]⟩, ?_⟩
      · rw [Finset.coe_insert]
        exact cl.1.insert fun y hy _ => safe y hy
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact ⟨U, hu, hx⟩
        obtain ⟨W, hw, yw⟩ := loc y h
        exact ⟨W, (Finset.mem_sdiff.mp hw).1, yw⟩
  obtain ⟨S, cl, _⟩ := greedy n F (Finset.Subset.refl _) size
  exact hind ((not_cliqueFree_iff_top_isContained n).mp cl.not_cliqueFree)
