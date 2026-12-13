import OMAReductions.R_Erdos101_erdos_101_R14_H2_R2

namespace OMA.R_Erdos101_erdos_101_R14_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-!
A linear family of four-sets packs edge-disjoint copies of K₄ in its shadow.
The graph removal lemma should give positive K₄ density. We ask for clean
copies only. A triple in one block costs O(n²) choices times n for the
last vertex. Two disjoint pairs with a common external witness cost O(n³)
choices since at most n blocks pass through each vertex.

The geometric question left over concerns a fixed sixteen-point pattern.
Its four corners determine all twelve other points, in six unordered pairs.
-/

/-- Supersaturation for the clean expansion of K₄ in a linear four-graph. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (V I : Type) [DecidableEq V] (S : Finset V) (D : Finset I) (A : I → Finset V),
      N ≤ S.card → δ * (S.card : ℝ)^2 ≤ (D.card : ℝ) →
      (∀ i ∈ D, A i ⊆ S ∧ (A i).card = 4) →
      (∀ i ∈ D, ∀ j ∈ D, ∀ x ∈ A i, ∀ y ∈ A i,
        x ≠ y → x ∈ A j → y ∈ A j → i = j) →
      ε * (S.card : ℝ)^4 ≤ (((S.powersetCard 4).filter (fun Q =>
          (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
            ∃ i ∈ D, x ∈ A i ∧ y ∈ A i ∧ ∀ z ∈ Q, z ∈ A i → z = x ∨ z = y) ∧
          (∀ i ∈ D, ∀ j ∈ D, i ≠ j →
            2 ≤ (Q ∩ A i).card → 2 ≤ (Q ∩ A j).card →
            ∀ z ∈ A i, z ∈ A j → z ∈ Q))).card : ℝ)

/-- Geometric sparsity of complete quadrangles with twelve distinct witnesses. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S.powersetCard 4).filter (fun Q =>
          (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ z ∈ Q, z ∈ line[ℝ, x, y] → z = x ∨ z = y) ∧
          (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
            line[ℝ, x, y] ≠ line[ℝ, u, v] →
            ∀ z ∈ S, z ∈ line[ℝ, x, y] → z ∈ line[ℝ, u, v] → z ∈ Q))).card : ℝ) < ε * (S.card : ℝ)^4

open OMA.R_Erdos101_erdos_101_R14_H2_R2

lemma unpack {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {x : α}
    (h : x ∈ @Finset.filter α p d s) : x ∈ s ∧ p x := Finset.mem_filter.mp h

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R14_H2_R2.H2 := by
  intro pack sparse c hc _
  obtain ⟨ε, he, n, hn⟩ := pack (Real.sqrt c / 12) (by positivity)
  obtain ⟨m, hm⟩ := sparse ε he
  refine ⟨max n m, ?_⟩
  intro S Hcen SL SR B D hsize hfree hB _ hd
  have rich := fun L h => (hB L).mp h
  let A := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  have lower := hn ℝ² (AffineSubspace ℝ ℝ²) S B A
    ((le_max_left _ _).trans hsize) hd
    (fun L h => ⟨Finset.filter_subset _ _, four_points (rich L h)⟩)
  have lin : ∀ i ∈ B, ∀ j ∈ B, ∀ x ∈ A i, ∀ y ∈ A i,
      x ≠ y → x ∈ A j → y ∈ A j → i = j := by
    intro i hi j hj x hx y hy ne hx' hy'
    exact (line_through (rich i hi) (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 ne).symm.trans
      (line_through (rich j hj) (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2 ne)
  exfalso
  apply (hm S ((le_max_right _ _).trans hsize) hfree).not_ge
  refine (lower lin).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro Q hQ
  obtain ⟨hq, pairs, unique⟩ := unpack hQ
  have sub := (Finset.mem_powersetCard.mp hq).1
  have side : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      line[ℝ, x, y] ∈ B ∧ 2 ≤ (Q ∩ A (line[ℝ, x, y])).card ∧
      ∀ z ∈ Q, z ∈ line[ℝ, x, y] → z = x ∨ z = y := by
    intro x hx y hy ne
    obtain ⟨L, hL, ax, ay, only⟩ := pairs x hx y hy ne
    rw [line_through (rich L hL) (Finset.mem_filter.mp ax).2 (Finset.mem_filter.mp ay).2 ne]
    refine ⟨hL, Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, ax⟩,
      y, Finset.mem_inter.mpr ⟨hy, ay⟩, ne⟩, ?_⟩
    exact fun z hz hzL => only z hz (Finset.mem_filter.mpr ⟨sub hz, hzL⟩)
  refine Finset.mem_filter.mpr ⟨hq, ?_, ?_⟩
  · intro x hx y hy ne
    exact ⟨rich _ (side x hx y hy ne).1, (side x hx y hy ne).2.2⟩
  · intro x hx y hy ne u hu v hv uv diff z hz hxy huv
    obtain ⟨a, b, _⟩ := side x hx y hy ne
    obtain ⟨d, e, _⟩ := side u hu v hv uv
    exact unique _ a _ d diff b e z (Finset.mem_filter.mpr ⟨hz, hxy⟩)
      (Finset.mem_filter.mpr ⟨hz, huv⟩)

end OMA.R_Erdos101_erdos_101_R14_H2_R2_H2_R1
