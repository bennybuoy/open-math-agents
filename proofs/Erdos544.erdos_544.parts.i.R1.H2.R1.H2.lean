import OMAReductions.R_Erdos544_erdos_544_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R1_H2_R1.H2 := by
  rintro k d n m _ ⟨G, hG, edgeG⟩ ⟨H, hH, edgeH⟩
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let F := G.sum H
  refine ⟨F.comap e, ?_, ?_⟩
  · have free : ∀ x y z, ¬ (F.Adj x y ∧ F.Adj y z ∧ F.Adj x z) := by
      rintro (x | x) (y | y) (z | z) <;> simp [F, hG, hH]
    exact fun x y z => free (e x) (e y) (e z)
  · intro S hS
    let T := S.map e.toEmbedding
    have size : T.toLeft.card + T.toRight.card = k + d :=
      Finset.card_toLeft_add_card_toRight.trans ((Finset.card_map _).trans hS)
    suffices ∃ x ∈ T, ∃ y ∈ T, F.Adj x y by
      obtain ⟨x, hx, y, hy, hxy⟩ := this
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨a, ha, b, hb, hxy⟩
    by_cases h : k ≤ T.toLeft.card
    · obtain ⟨U, sub, card⟩ := Finset.exists_subset_card_eq h
      obtain ⟨a, ha, b, hb, hab⟩ := edgeG U card
      exact ⟨.inl a, Finset.mem_toLeft.mp (sub ha), .inl b, Finset.mem_toLeft.mp (sub hb), hab⟩
    · have hr : d + 1 ≤ T.toRight.card := by omega
      obtain ⟨U, sub, card⟩ := Finset.exists_subset_card_eq hr
      obtain ⟨a, ha, b, hb, hab⟩ := edgeH U card
      exact ⟨.inr a, Finset.mem_toRight.mp (sub ha), .inr b, Finset.mem_toRight.mp (sub hb), hab⟩
