import OMAReductions.R_Erdos642_erdos_642_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2_H2_R2.H3 := by
  classical
  intro n G b v p
  refine le_trans (Set.ncard_le_ncard ?_) ((Set.ncard_union_le
    (↑p.edges.toFinset : Set (Sym2 (Fin n))) {e | p.IsChord e}).trans ?_)
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rintro ⟨he, hxy⟩
      change x ∈ p.support.toFinset ∧ y ∈ p.support.toFinset ∧ b x ≠ b y at hxy
      by_cases h : s(x, y) ∈ p.edges
      · exact Or.inl (List.mem_toFinset.mpr h)
      · exact Or.inr ⟨he, h, List.mem_toFinset.mp hxy.1, List.mem_toFinset.mp hxy.2.1⟩
  · rw [Set.ncard_coe_finset]
    exact Nat.add_le_add_right (p.edges.toFinset_card_le.trans_eq p.length_edges) _
