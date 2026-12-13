import OMAReductions.R_Erdos812_erdos_812_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos812_erdos_812_parts_ii_R1_H2_R1.H1 := by
  classical
  let P (a b : ℕ) := ∃ m : ℕ, ∀ (k : ℕ) (G : SimpleGraph (Fin k))
      (T : Finset (Fin k)), m ≤ T.card →
      (∃ S ⊆ T, S.card = a ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
      (∃ S ⊆ T, S.card = b ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v)
  have ramsey (a b : ℕ) : P a b := by
    induction a generalizing b with
    | zero => exact ⟨0, fun _ _ _ _ => Or.inl ⟨∅, by simp⟩⟩
    | succ a ia =>
      induction b with
      | zero => exact ⟨0, fun _ _ _ _ => Or.inr ⟨∅, by simp⟩⟩
      | succ b ib =>
        obtain ⟨r, hr⟩ := ia (b+1)
        obtain ⟨s, hs⟩ := ib
        refine ⟨r+s+1, ?_⟩
        intro k G T ht
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
        let A := (T.erase x).filter (G.Adj x)
        let B := (T.erase x).filter (fun y => ¬ G.Adj x y)
        have ha : A ⊆ T := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        have hb : B ⊆ T := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        by_cases h : r ≤ A.card
        · rcases hr k G A h with ⟨S, sub, size, adj⟩ | ⟨S, sub, size, ind⟩
          · have edge (y) (hy : y ∈ S) : G.Adj x y := (Finset.mem_filter.mp (sub hy)).2
            have out : x ∉ S := fun he => G.loopless.irrefl x (edge x he)
            refine Or.inl ⟨insert x S, Finset.insert_subset hx (sub.trans ha),
              by rw [Finset.card_insert_of_notMem out, size], ?_⟩
            intro u hu v hv ne
            rcases Finset.mem_insert.mp hu with rfl | hus <;>
              rcases Finset.mem_insert.mp hv with rfl | hvs
            · exact (ne rfl).elim
            · exact edge _ hvs
            · exact (edge _ hus).symm
            · exact adj _ hus _ hvs ne
          · exact Or.inr ⟨S, sub.trans ha, size, ind⟩
        · have sum : A.card + B.card = T.card - 1 :=
            (Finset.card_filter_add_card_filter_not (s := T.erase x) (G.Adj x)).trans
              (Finset.card_erase_of_mem hx)
          rcases hs k G B (by omega) with ⟨S, sub, size, adj⟩ | ⟨S, sub, size, ind⟩
          · exact Or.inl ⟨S, sub.trans hb, size, adj⟩
          · have edge (y) (hy : y ∈ S) : ¬ G.Adj x y := (Finset.mem_filter.mp (sub hy)).2
            have out : x ∉ S := fun he =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (sub he)).1).1 rfl
            refine Or.inr ⟨insert x S, Finset.insert_subset hx (sub.trans hb),
              by rw [Finset.card_insert_of_notMem out, size], ?_⟩
            intro u hu v hv ne
            rcases Finset.mem_insert.mp hu with rfl | hus <;>
              rcases Finset.mem_insert.mp hv with rfl | hvs
            · exact (ne rfl).elim
            · exact edge _ hvs
            · exact fun e => edge _ hus e.symm
            · exact ind _ hus _ hvs ne
  intro n
  obtain ⟨m, hm⟩ := ramsey n n
  refine ⟨m, fun G => ?_⟩
  rcases hm m G Finset.univ (by simp) with ⟨S, _, size, h⟩ | ⟨S, _, size, h⟩
  · exact ⟨S, size, Or.inl h⟩
  · exact ⟨S, size, Or.inr h⟩
