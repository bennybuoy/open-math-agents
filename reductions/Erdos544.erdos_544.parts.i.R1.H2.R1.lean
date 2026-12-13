import OMAReductions.R_Erdos544_erdos_544_parts_i_R1

namespace OMA.R_Erdos544_erdos_544_parts_i_R1_H2_R1

-- Triangle-free graphs of arbitrarily large order / independence number ratio.
def H1 : Prop :=
  ∀ r : ℕ, ∃ d : ℕ, 2 ≤ d ∧
    (∃ G : SimpleGraph (Fin (d * r)),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (d * r)), S.card = d + 1 → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v))

-- Disjoint union adds the two independence budgets.
def H2 : Prop :=
  ∀ k d n m : ℕ, 1 ≤ k →
    (∃ G : SimpleGraph (Fin (n)),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (n)), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    (∃ G : SimpleGraph (Fin (m)),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (m)), S.card = d + 1 → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    (∃ G : SimpleGraph (Fin (n + m)),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (n + m)), S.card = k + d → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v))

-- Fixed-window interpolation. For each fixed length, eventually the first
-- increment captures at least half the average (rounded down).
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n t : ℕ,
    (∃ G : SimpleGraph (Fin (n)),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (n)), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    (∃ G : SimpleGraph (Fin (n + d * (2 * t))),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (n + d * (2 * t))), S.card = k + d → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    (∃ G : SimpleGraph (Fin (n + t)),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin (n + t)), S.card = k + 1 → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v))

theorem main : H1 → H2 → H3 → OMA.R_Erdos544_erdos_544_parts_i_R1.H2 := by
  intro ratio unionBound interpolate M
  obtain ⟨d, hd, gadget⟩ := ratio (2 * M)
  obtain ⟨K, hK⟩ := interpolate d hd
  refine ⟨max K 1, ?_⟩
  intro k hk n witness
  exact hK k (le_of_max_le_left hk) n M witness
    (unionBound k d n (d * (2 * M)) (le_of_max_le_right hk) witness gadget)

end OMA.R_Erdos544_erdos_544_parts_i_R1_H2_R1
