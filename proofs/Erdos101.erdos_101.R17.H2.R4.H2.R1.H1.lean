import OMAReductions.R_Erdos101_erdos_101_R17_H2_R4_H2_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R4_H2_R1.H1 := by
  intro S _ x _
  let N := S.filter (fun y => y ≠ x ∧ line[ℝ, y, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let T := fun y : ℝ² => S.filter (fun z => z ∈ line[ℝ, y, x])
  -- Use the diagonal slot for the pair starting at x.
  let B := fun y : ℝ² => (T y).image (fun z => if z = y then (x,y) else (y,z))
  have bound : (N.biUnion B).card ≤ 4 * N.card := by
    rw [Nat.mul_comm]
    refine card_biUnion_le_card_mul _ _ _ fun y hy => ?_
    apply card_image_le.trans
    have h : (↑(line[ℝ, y, x]) ∩ (S : Set ℝ²)).ncard = 4 :=
      (mem_filter.mp hy).2.2.2
    have e : (↑(line[ℝ, y, x]) ∩ (S : Set ℝ²)) = ↑(T y) := by
      ext z
      simp [T, and_comm]
    rw [e, Set.ncard_coe_finset] at h
    exact h.le
  refine le_trans ?_ (Nat.add_le_add_left bound _)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  rintro ⟨a,b⟩ hp
  obtain ⟨hab, hne, hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  change b ≠ a at hne
  change line[ℝ, b, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) at hr
  have hl : b ∈ line[ℝ, b, a] := left_mem_affineSpan_pair _ _ _
  have ht : a ∈ line[ℝ, b, a] := right_mem_affineSpan_pair _ _ _
  apply mem_union.mpr
  by_cases hx : x ∈ line[ℝ, b, a]
  · right
    apply mem_biUnion.mpr
    by_cases he : a = x
    · subst a
      refine ⟨b, mem_filter.mpr ⟨hb,hne,hr⟩, mem_image.mpr ?_⟩
      exact ⟨b, mem_filter.mpr ⟨hb,hl⟩, if_pos rfl⟩
    · have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne ht hx he
      refine ⟨a, mem_filter.mpr ⟨ha,he,by rw [eq]; exact hr⟩, mem_image.mpr ?_⟩
      exact ⟨b, mem_filter.mpr ⟨hb,by rw [eq]; exact hl⟩, if_neg hne⟩
  · left
    have ha' := mem_erase.mpr ⟨show a ≠ x from fun e => hx (e ▸ ht : x ∈ line[ℝ, b, a]), ha⟩
    have hb' := mem_erase.mpr ⟨show b ≠ x from fun e => hx (e ▸ hl : x ∈ line[ℝ, b, a]), hb⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb'⟩, hne, ?_⟩
    change line[ℝ, b, a] ∈ linesWithPointsFor 4 (↑(S.erase x))
    refine ⟨⟨b,hb',a,ha',hne,rfl⟩, ?_⟩
    have e : (↑(line[ℝ, b, a]) ∩ (↑(S.erase x) : Set ℝ²)) =
        (↑(line[ℝ, b, a]) ∩ (S : Set ℝ²)) := by
      ext z
      simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_coe, mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hz => hx (hz ▸ h.1), h.2⟩⟩
    rw [e]
    exact hr.2
