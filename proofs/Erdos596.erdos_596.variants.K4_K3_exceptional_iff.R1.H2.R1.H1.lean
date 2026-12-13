import OMAReductions.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1_H2_R1.H1 := by
  classical
  intro W G C cover free
  -- Keep an edge only in the first graph that covers it.
  let d : ℕ → SimpleGraph W := fun j =>
    { Adj := fun a b => G.Adj a b ∧ (C j).Adj a b ∧ ∀ i < j, ¬ (C i).Adj a b
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, fun i hi e => h.2.2 i hi e.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · ext a b
    rw [iSup_adj]
    constructor
    · intro hab
      have h := cover a b hab
      exact ⟨Nat.find h, hab, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩
    · rintro ⟨j, hj⟩
      exact hj.1
  · intro i j hij
    rw [disjoint_iff]
    ext a b
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro hi hj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hj.2.2 i h hi.2.1
    · exact hi.2.2 j h hj.2.1
  · intro j
    have sub : d j ≤ C j := fun _ _ h => h.2.1
    exact fun h => free j (h.mono_right sub)
