import OMAReductions.R_Erdos101_erdos_101_R22_H2_R1

/-!
A linear family of four-sets gives edge-disjoint copies of K₄ in its shadow.
Selecting one triangle per copy and applying triangle removal forces cubically
many triangles. Only quadratically many can belong to a single block.
For planar traces the remaining triangles have three distinct supporting lines,
each carrying two more points. This leaves a nine-point pattern counting problem.
-/

namespace OMA.R_Erdos101_erdos_101_R22_H2_R1_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R22_H2_R1
open scoped Classical Finset

/-- Triangle removal for the shadow of an indexed linear four-uniform family. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] (S : Finset α) (B : Finset β) (F : β → Finset α),
      N ≤ S.card →
      (∀ i ∈ B, F i ⊆ S ∧ (F i).card = 4) →
      (∀ i ∈ B, ∀ j ∈ B, ∀ x y : α, x ≠ y →
        x ∈ F i → y ∈ F i → x ∈ F j → y ∈ F j → i = j) →
      ε * (S.card : ℝ) ^ 2 ≤ B.card →
      δ * (S.card : ℝ) ^ 3 ≤
        (((S ×ˢ S ×ˢ S).filter (fun t =>
          let (x, y, z) := t
          x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
          (∃ i ∈ B, x ∈ F i ∧ y ∈ F i ∧ z ∉ F i) ∧
          (∃ j ∈ B, y ∈ F j ∧ z ∈ F j) ∧
          (∃ k ∈ B, z ∈ F k ∧ x ∈ F k))).card : ℝ)

/-- Sparsity of ordered nondegenerate triangles with two extra points per side
(on the full supporting lines, without any betweenness requirement). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S).filter (fun t =>
      let (x, y, z) := t
      z ∉ line[ℝ, x, y] ∧
      ((line[ℝ, x, y] : Set ℝ²) ∩ S).ncard = 4 ∧
      ((line[ℝ, y, z] : Set ℝ²) ∩ S).ncard = 4 ∧
      ((line[ℝ, z, x] : Set ℝ²) ∩ S).ncard = 4)).card : ℝ) <
      δ * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R22_H2_R1.H2 := by
  intro lower upper ε hε _
  obtain ⟨δ, hδ, n, hl⟩ := lower ε hε
  obtain ⟨m, hu⟩ := upper δ hδ
  refine ⟨max n m, ?_⟩
  intro S SL SR B₂ B₃ B₄ B' hn hf _ _ hB _ _ _ hd
  exfalso
  let F := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  have through : ∀ L ∈ B₄, ∀ x y : ℝ², x ≠ y → x ∈ F L → y ∈ F L →
      line[ℝ, x, y] = L := by
    intro L hL x y hxy hx hy
    exact line_through ((hB L).mp hL) (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 hxy
  have rich : ∀ L ∈ B₄, ∀ x y : ℝ², x ≠ y → x ∈ F L → y ∈ F L →
      ((line[ℝ, x, y] : Set ℝ²) ∩ S).ncard = 4 := by
    intro L hL x y hxy hx hy
    rw [through L hL x y hxy hx hy]
    exact ((hB L).mp hL).2
  have bound := hl ℝ² (AffineSubspace ℝ ℝ²) S B₄ F (le_trans (le_max_left _ _) hn)
    (fun L hL => ⟨Finset.filter_subset _ _, four_points ((hB L).mp hL)⟩)
    (fun L hL M hM x y hxy hx hy hx' hy' =>
      (through L hL x y hxy hx hy).symm.trans (through M hM x y hxy hx' hy')) hd
  apply (hu S (le_trans (le_max_right _ _) hn) hf).not_ge
  refine bound.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  rintro ⟨x, y, z⟩ ht
  obtain ⟨htS, hxy, hyz, hzx, ⟨L, hL, hx, hy, hnz⟩,
    ⟨M, hM, hy', hz⟩, ⟨K, hK, hz', hx'⟩⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨htS, ?_, rich L hL x y hxy hx hy,
    rich M hM y z hyz hy' hz, rich K hK z x hzx hz' hx'⟩
  change z ∉ line[ℝ, x, y]
  rw [through L hL x y hxy hx hy]
  exact fun h => hnz (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h⟩)

end OMA.R_Erdos101_erdos_101_R22_H2_R1_H2_R1
