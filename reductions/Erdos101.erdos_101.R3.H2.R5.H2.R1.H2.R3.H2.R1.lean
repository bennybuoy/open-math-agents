import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H2_R1

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N ≤ U.card →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    δ * (U.card : ℝ) ^ 2 ≤ A.card →
    let edge := fun x y : ℝ² => ∃ L ∈ A, x ∈ L ∧ y ∈ L
    let T := (U ×ˢ (U ×ˢ U)).filter fun t =>
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²) ∧
      edge t.1 t.2.1 ∧ edge t.2.1 t.2.2 ∧ edge t.2.2 t.1
    ε * (U.card : ℝ) ^ 3 ≤ T.card

def H2 : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ U : Finset ℝ²,
    N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, Disjoint U (P i)) →
      NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
      (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
      (∀ i : Fin 4, (δ / 2) * (U.card : ℝ) ≤ ((P i).card : ℝ) ^ 2) →
      (∀ I ⊆ (univ.biUnion P ×ˢ (univ : Finset (Fin 2))),
        AlgebraicIndependent ℚ (fun z : ↥I => z.val.1 z.val.2) →
        3 * δ * ((∑ i, (P i).card : ℕ) : ℝ) ≤
          (K : ℝ) * (((univ.biUnion P ×ˢ (univ : Finset (Fin 2))) \ I).card : ℝ)) →
      ∀ W : Fin 4 → Finset ℝ²,
        (∀ i, W i ⊆ U) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        (∀ i, ∀ q ∈ W i,
          ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L) →
          (∀ i : Fin 4, ∀ q ∈ W i, δ * (U.card : ℝ) ≤ ((A.filter (fun L => q ∈ L)).card : ℝ)) →
          let edge := fun x y : ℝ² => ∃ L ∈ A, x ∈ L ∧ y ∈ L
          let T := (U ×ˢ (U ×ˢ U)).filter fun t =>
            ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²) ∧
            edge t.1 t.2.1 ∧ edge t.2.1 t.2.2 ∧ edge t.2.2 t.1
          (T.card : ℝ) < ε * (U.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3.H2 := by
  intro lower upper K δ hδ
  obtain ⟨ε, hε, M, hm⟩ := lower δ hδ
  obtain ⟨N, hn⟩ := upper K δ hδ ε hε
  refine ⟨max M N, ?_⟩
  intro U size P dp du cap budget bal rank W sub dw gen A rich deg
  by_contra! dense
  have capU : NonCollinearFor 5 (U : Set ℝ²) := by
    intro S hS hcard
    apply cap S _ hcard
    exact fun x hx => Finset.mem_union_left _ (hS hx)
  exact (not_lt_of_ge (hm U A ((le_max_left _ _).trans size) capU
    (fun L hL => (rich L hL).1) dense))
    (hn U ((le_max_right _ _).trans size) P dp du cap budget bal rank W sub dw gen A rich deg)

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H2_R1
