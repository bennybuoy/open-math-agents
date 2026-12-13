import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1_H2_R2

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R2.H1 := by
  intro n m d G S ind size
  let N := fun (T : Finset (Fin m)) (x : Fin m) => T.filter (G.Adj x)
  have large (T : Finset (Fin m)) (ht : d+1 + n*d ≤ T.card) :
      ∃ x ∈ T, d ≤ (N T x).card := by
    by_contra! low
    have greedy (r : ℕ) (U : Finset (Fin m)) (sub : U ⊆ T)
        (hu : d+1 + r*d ≤ U.card) :
        ∃ I ⊆ U, Gᶜ.IsNClique r I := by
      induction r generalizing U with
      | zero => exact ⟨∅, Finset.empty_subset _, by simp [isNClique_iff]⟩
      | succ r ih =>
        rw [Nat.succ_mul] at hu
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
        let D := insert x (N T x)
        have hd : D.card ≤ d :=
          (Finset.card_insert_le _ _).trans (low x (sub hx))
        have rem : d+1 + r*d ≤ (U \ D).card := by
          have := Finset.le_card_sdiff D U
          omega
        obtain ⟨I,hi,hc⟩ := ih (U \ D) (Finset.sdiff_subset.trans sub) rem
        have out (y) (hy : y ∈ I) := (Finset.mem_sdiff.mp (hi hy)).2
        have xi : x ∉ I := fun h => out x h (Finset.mem_insert_self _ _)
        refine ⟨insert x I, Finset.insert_subset hx (hi.trans Finset.sdiff_subset), ?_, ?_⟩
        · rw [Finset.coe_insert, isClique_insert]
          refine ⟨hc.isClique, fun y hy ne => (G.compl_adj x y).mpr ⟨ne, fun adj => ?_⟩⟩
          exact out y hy (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨sub (Finset.mem_sdiff.mp (hi hy)).1, adj⟩))
        · rw [Finset.card_insert_of_notMem xi, hc.card_eq]
    obtain ⟨I,_,hc⟩ := greedy n T (Finset.Subset.refl _) ht
    exact ind ((not_cliqueFree_iff_top_isContained n).mp (fun h => h I hc))
  suffices pack : ∀ (k : ℕ) (T : Finset (Fin m)), k*(d+1) + n*d ≤ T.card →
      ∃ F : Finset (Finset (Fin m)), F.card = k ∧
      (∀ B ∈ F, B ⊆ T ∧ B.card = d+1 ∧ ∃ x ∈ B, ∀ y ∈ B, y ≠ x → G.Adj x y) ∧
      (∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C) from pack d S size
  intro k
  induction k with
  | zero => exact fun _ _ => ⟨∅, by simp⟩
  | succ k ih =>
    intro T ht
    rw [Nat.succ_mul] at ht
    obtain ⟨x,hx,deg⟩ := large T (by omega)
    obtain ⟨L,hl,cl⟩ := Finset.exists_subset_card_eq deg
    have adj (y) (hy : y ∈ L) := (Finset.mem_filter.mp (hl hy)).2
    let B := insert x L
    have cb : B.card = d+1 := by
      rw [show B = insert x L from rfl, Finset.card_insert_of_notMem
        (show x ∉ L from fun h => (adj x h).ne rfl), cl]
    have xb : x ∈ B := Finset.mem_insert_self _ _
    obtain ⟨F,cf,good,disj⟩ := ih (T \ B) (by
      have := Finset.le_card_sdiff B T
      omega)
    have sep (C) (hc : C ∈ F) : Disjoint C B :=
      Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp ((good C hc).1 h)).2
    have fresh : B ∉ F := fun h => Finset.disjoint_left.mp (sep B h) xb xb
    refine ⟨insert B F, by rw [Finset.card_insert_of_notMem fresh, cf], ?_, ?_⟩
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · refine ⟨Finset.insert_subset hx (hl.trans (Finset.filter_subset _ _)), cb,
          x, xb, fun y hy ne => adj y ((Finset.mem_insert.mp hy).resolve_left ne)⟩
      · obtain ⟨sub,rest⟩ := good C hc
        exact ⟨sub.trans Finset.sdiff_subset, rest⟩
    · intro C hc E he ne
      rcases Finset.mem_insert.mp hc with rfl | hc <;>
        rcases Finset.mem_insert.mp he with rfl | he
      · exact (ne rfl).elim
      · exact (sep _ he).symm
      · exact sep _ hc
      · exact disj _ hc _ he ne
