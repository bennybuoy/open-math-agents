import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3_H1_R1.H1 := by
  classical
  intro V inst H
  let family : Set (Set V) := {S | ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y}
  have hne : family.Nonempty := ⟨∅, by simp [family]⟩
  obtain ⟨S, hS, hmax⟩ := (Set.toFinite family).exists_maximal hne
  refine ⟨S, hS, ?_⟩
  intro x hx
  by_contra h
  have hi : insert x S ∈ family := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbS
    · exact hab.ne rfl
    · exact h ⟨b, hbS, hab⟩
    · exact h ⟨a, haS, hab.symm⟩
    · exact hS a haS b hbS hab
  exact hx (hmax hi (Set.subset_insert x S) (Set.mem_insert x S))
