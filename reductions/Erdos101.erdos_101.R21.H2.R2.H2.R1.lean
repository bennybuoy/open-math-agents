import OMAReductions.R_Erdos101_erdos_101_R21_H2_R2

/-!
# Clean complete quadrangles

H1 is a finite graph removal problem. Make each block a clique in the shadow graph.
These cliques are edge-disjoint, so the K₄ removal lemma gives Ω(n⁴) four-cliques.
Those with three corners in a block cost O(n³) choices. Two adjacent sides cannot
then share an external point by linearity. For opposite sides sharing such a point,
choose the point and one endpoint on each side. The remaining endpoints each have
at most two choices, again costing O(n³).

H2 is the geometric question left over. Count unordered quadrangles with two
extra points on every side, all twelve extra points distinct. This formulation
involves only the point set, with no chosen web, partition or degree conditions.
-/

namespace OMA.R_Erdos101_erdos_101_R21_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Supersaturation in the shadow of a linear four-uniform hypergraph. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (α : Type) [DecidableEq α] (W : Finset α) (Q : Finset (Finset α)),
      N ≤ W.card →
      (∀ F ∈ Q, F ⊆ W ∧ F.card = 4) →
      (∀ F ∈ Q, ∀ G ∈ Q, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a ∈ G → b ∈ G → F = G) →
      d * (W.card : ℝ) ^ 2 ≤ Q.card →
              c * (W.card : ℝ) ^ 4 ≤ ((W.powersetCard 4).filter (fun T =>
          ∃ B : Finset α → Finset α,
            (∀ e ∈ T.powersetCard 2, B e ∈ Q ∧ B e ∩ T = e) ∧
    Set.PairwiseDisjoint (↑(T.powersetCard 2) : Set (Finset α)) (fun e => B e \ T))).card

/-- Vanishing density of six-sided configurations on sixteen distinct points. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ W : Finset ℝ², N ≤ W.card →
    NonCollinearFor 5 (W : Set ℝ²) →
          (((W.powersetCard 4).filter (fun T =>
        ∃ L : Finset ℝ² → AffineSubspace ℝ ℝ²,
          (∀ e ∈ T.powersetCard 2, L e ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
            T.filter (fun p => p ∈ L e) = e ∧ (((W.filter (fun p => p ∈ L e)) \ T)).card = 2) ∧
          Set.PairwiseDisjoint (↑(T.powersetCard 2) : Set (Finset ℝ²))
      (fun e => ((W.filter (fun p => p ∈ L e)) \ T)))).card : ℝ) < c * (W.card : ℝ) ^ 4

lemma transfer {W T : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F.card = 4 ∧ ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²),
      F = W.filter (fun p => p ∈ L))
        (ht : T ⊆ W) (h :
      ∃ B : Finset ℝ² → Finset ℝ²,
        (∀ e ∈ T.powersetCard 2, B e ∈ Q ∧ B e ∩ T = e) ∧
      Set.PairwiseDisjoint (↑(T.powersetCard 2) : Set (Finset ℝ²)) (fun e => B e \ T)) :
    ∃ L : Finset ℝ² → AffineSubspace ℝ ℝ²,
      (∀ e ∈ T.powersetCard 2, L e ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        T.filter (fun p => p ∈ L e) = e ∧ (((W.filter (fun p => p ∈ L e)) \ T)).card = 2) ∧
      Set.PairwiseDisjoint (↑(T.powersetCard 2) : Set (Finset ℝ²))
      (fun e => ((W.filter (fun p => p ∈ L e)) \ T)) := by
  obtain ⟨B, hb, hd⟩ := h
  choose l hl he using fun e he => (hQ (B e) (hb e he).1).2
  let L : Finset ℝ² → AffineSubspace ℝ ℝ² :=
    fun e => if h : e ∈ T.powersetCard 2 then l e h else ⊥
  have eqB (e : Finset ℝ²) (h : e ∈ T.powersetCard 2) :
      B e = W.filter (fun p => p ∈ L e) := by
    simpa only [L, dif_pos h] using he e h
  have extB (e : Finset ℝ²) (h : e ∈ T.powersetCard 2) :
      ((W.filter (fun p => p ∈ L e)) \ T) = B e \ T := by rw [← eqB e h]
  refine ⟨L, ?_, ?_⟩
  · intro e h
    refine ⟨by simpa only [L, dif_pos h] using hl e h, ?_, ?_⟩
    · refine Eq.trans ?_ (hb e h).2
      rw [eqB e h]
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun a => ⟨⟨ht a.1, a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩
    · rw [extB e h]
      have hc := Finset.card_sdiff_add_card_inter (B e) T
      rw [(hb e h).2, (Finset.mem_powersetCard.mp h).2, (hQ _ (hb e h).1).1] at hc
      omega
  · intro e he f hf hn
    change Disjoint (((W.filter (fun p => p ∈ L e)) \ T)) (((W.filter (fun p => p ∈ L f)) \ T))
    rw [extB e he, extB f hf]
    exact hd he hf hn

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R21_H2_R2.H2 := by
  intro hs hg d hd
  obtain ⟨c, hc, n, hn⟩ := hs d hd
  obtain ⟨m, hm⟩ := hg c hc
  refine ⟨max n m, ?_⟩
  intro U V X Y Q W hw h5 _ _ _ _ _ _ _ _ _ _ _ _ hQ _ _
  by_contra! h
  have blocks : ∀ F ∈ Q, F.card = 4 ∧ ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²),
      F = W.filter (fun p => p ∈ L) := by
    intro F hf
    exact ⟨(hQ F hf).2.1, (hQ F hf).2.2.2.2.2.2⟩
  have lower := hn ℝ² W Q (le_trans (le_max_left _ _) hw)
    (fun F hf => ⟨(hQ F hf).1, (blocks F hf).1⟩) (by
      intro F hf G hg a ha b hb hab ha' hb'
      obtain ⟨L, hl, ef⟩ := (blocks F hf).2
      obtain ⟨K, hk, eg⟩ := (blocks G hg).2
      exact OMA.R_Erdos101_erdos_101_R21_H2_R2.four_block_unique_of_two_pts
        hl hk ef eg hab ha hb ha' hb') h
  apply (not_lt_of_ge (lower.trans _)) (hm W (le_trans (le_max_right _ _) hw) h5)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro T ht
  obtain ⟨ht, hclean⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht, transfer blocks (Finset.mem_powersetCard.mp ht).1 hclean⟩

end OMA.R_Erdos101_erdos_101_R21_H2_R2_H2_R1
