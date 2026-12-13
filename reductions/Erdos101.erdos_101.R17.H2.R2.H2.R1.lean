import OMAReductions.R_Erdos101_erdos_101_R17_H2_R2

/-!
A lower-regular rectangle in the graph of rich joins.
H1 is a finite density increment lemma. A deficient rectangle of relative area
at least ε leaves two complementary rectangles, one of which has density
increased by at least dε/4 and retains at least dε/8 of the area (discard
smaller pieces before averaging). Iteration stops when density exceeds one.
H2 asks for just one sparse subrectangle in each macroscopic pair of patches.
Its relative size must be uniform in the patch scale δ.
-/

namespace OMA.R_Erdos101_erdos_101_R17_H2_R2_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R17_H2_R2
open scoped Classical

/-- Finite bipartite lower regularity by density increment. -/
def H1 : Prop :=
  ∀ d ε : ℝ, 0 < d → d < 1 → 0 < ε → ε ≤ 1 →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B : Finset ℝ²) (E : Finset (ℝ² × ℝ²)) (n : ℕ),
        A.card ≤ n → B.card ≤ n → E ⊆ A ×ˢ B →
        d * (n : ℝ)^2 ≤ E.card →
        ∃ X ⊆ A, ∃ Y ⊆ B,
          δ * (n : ℝ)^2 ≤ ((X ×ˢ Y).card : ℝ) ∧
          ∀ U ⊆ X, ∀ V ⊆ Y,
            ε * ((X ×ˢ Y).card : ℝ) ≤ ((U ×ˢ V).card : ℝ) →
            d / 2 * ((U ×ˢ V).card : ℝ) ≤ ((E ∩ (U ×ˢ V)).card : ℝ)

/-- A geometric obstruction to lower regularity. The two extra points on a
rich join can be anywhere in S, including outside both patches. -/
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ²,
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ X ⊆ S, ∀ Y ⊆ S, Disjoint X Y →
        δ * (S.card : ℝ)^2 ≤ ((X ×ˢ Y).card : ℝ) →
        ∃ U ⊆ X, ∃ V ⊆ Y,
          ε * ((X ×ˢ Y).card : ℝ) ≤ ((U ×ˢ V).card : ℝ) ∧
          (((U ×ˢ V).filter (fun pq =>
            line[ℝ, pq.1, pq.2] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) <
            t * ((U ×ˢ V).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17_H2_R2.H2 := by
  intro regular sparse c hc hc1
  obtain ⟨ε, he, he1, holes⟩ := sparse (c / 16 / 2) (by positivity)
  obtain ⟨δ, hd, extract⟩ := regular (c / 16) ε (by positivity) (by linarith) he he1
  obtain ⟨N, findHole⟩ := holes δ hd
  refine ⟨N, ?_⟩
  intro S Hcen SL SR B B' hn h5 hB _ _ _ _ _ hL hR hLR hsubB hsize _ _ _ h22 _ _
  have hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L h => (hB L).mp (hsubB h)
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SL.filter (fun p => p ∈ L)) ×ˢ (SR.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard4 : ∀ L ∈ B', (crossOf L).card = 4 := by
    intro L hL
    dsimp [crossOf]
    rw [Finset.card_product, (h22 L hL).1, (h22 L hL).2]
  have hsub : B'.biUnion crossOf ⊆ SL ×ˢ SR := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  let E := B'.biUnion crossOf
  have count : 4 * B'.card = E.card := by
    unfold E
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard4,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have dense : c / 16 * (S.card : ℝ)^2 ≤ E.card := by
    rw [← count, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨X, hx, Y, hy, area, lower⟩ := extract SL SR E S.card
    (Finset.card_le_card hL) (Finset.card_le_card hR) hsub dense
  obtain ⟨U, hu, V, hv, big, few⟩ := findHole S hn h5 X
    (hx.trans hL) Y (hy.trans hR) (Disjoint.mono hx hy hLR) area
  apply (not_le_of_gt few)
  refine (lower U hu V hv big).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro pq hpq
  obtain ⟨he', huv⟩ := Finset.mem_inter.mp hpq
  obtain ⟨L, hl, hp⟩ := Finset.mem_biUnion.mp he'
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨ha, haL⟩ := Finset.mem_filter.mp hp1
  obtain ⟨hb, hbL⟩ := Finset.mem_filter.mp hp2
  have ne : pq.1 ≠ pq.2 := fun eq => Finset.disjoint_left.mp hLR ha (eq ▸ hb)
  exact Finset.mem_filter.mpr ⟨huv, (line_through (hB' L hl) haL hbL ne).symm ▸ hB' L hl⟩

end OMA.R_Erdos101_erdos_101_R17_H2_R2_H2_R1
