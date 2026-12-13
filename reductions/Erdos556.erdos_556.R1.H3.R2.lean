import OMAReductions.R_Erdos556_erdos_556_R1

namespace OMA.R_Erdos556_erdos_556_R1_H3_R2

open SimpleGraph

/-- Two-colour cycle Ramsey bound, allowing overlap of the two graphs. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∀ A B : SimpleGraph (Fin (2 * n - 1)),
    (∀ x y, x ≠ y → A.Adj x y ∨ B.Adj x y) →
    cycleGraph n ⊑ A ∨ cycleGraph n ⊑ B

/-- The two small cycle bounds needed to start the induction. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m ≤ 8 →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * m - 3)),
      (⊤ : SimpleGraph (Fin (4 * m - 3))).IsEdgeColouring c →
      ∃ i, cycleGraph m ⊑ c i

/-- Structural step. If every restriction of order 4m-3 has a monochromatic
m-cycle for each shorter length m ≥ 7, avoiding length n forces a set of
2n-1 vertices on which one colour is absent. -/
def H3 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c →
      (∀ m : ℕ, 7 ≤ m → m < n →
        ∀ e : Fin (4 * m - 3) ↪ Fin (4 * n - 3),
          ∃ i, cycleGraph m ⊑ (c i).comap e) →
      (∀ i, ¬ cycleGraph n ⊑ c i) →
      ∃ i, ∃ e : Fin (2 * n - 1) ↪ Fin (4 * n - 3), ∀ x y, ¬ (c i).Adj (e x) (e y)

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1.H3 := by
  intro htwo hbase hstruct n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn c hc
    have cover : ∀ x y, x ≠ y → ∃ i, (c i).Adj x y := by
      intro x y hxy
      have h := (top_adj x y).mpr hxy
      rw [hc.1, iSup_adj] at h
      exact h
    by_contra hnone
    have hfree : ∀ i, ¬ cycleGraph n ⊑ c i := fun i hi => hnone ⟨i, hi⟩
    obtain ⟨i, e, hi⟩ := hstruct n hn c hc (by
      intro m hm hmn f
      let d := fun j => (c j).comap f
      have hd : (⊤ : SimpleGraph (Fin (4 * m - 3))).IsEdgeColouring d := by
        constructor
        · symm
          apply top_unique
          intro x y hxy
          exact iSup_adj.mpr (cover (f x) (f y) (f.injective.ne hxy.ne))
        · intro a b hab
          exact disjoint_left.mpr fun x y =>
            disjoint_left.mp (hc.2 a b hab) (f x) (f y)
      by_cases h : m ≤ 8
      · exact hbase m hm h d hd
      · exact ih m hmn (by omega) d hd) hfree
    have pair : ∃ a b : Fin 3, ∀ j : Fin 3, j = i ∨ j = a ∨ j = b := by
      fin_cases i
      · exact ⟨1, 2, by decide⟩
      · exact ⟨0, 2, by decide⟩
      · exact ⟨0, 1, by decide⟩
    obtain ⟨a, b, hab⟩ := pair
    have avoid : ∀ j, ¬ cycleGraph n ⊑ (c j).comap e := by
      intro j hj
      exact hfree j (hj.trans (Embedding.comap e (c j)).isContained)
    refine (htwo n hn ((c a).comap e) ((c b).comap e) ?_).elim (avoid a) (avoid b)
    intro x y hxy
    obtain ⟨j, hj⟩ := cover (e x) (e y) (e.injective.ne hxy)
    rcases hab j with rfl | rfl | rfl
    · exact (hi x y hj).elim
    · exact Or.inl hj
    · exact Or.inr hj

end OMA.R_Erdos556_erdos_556_R1_H3_R2
