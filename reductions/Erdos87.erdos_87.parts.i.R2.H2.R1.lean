import OMAReductions.R_Erdos87_erdos_87_parts_i_R2

/-!
At a fixed host order n, choose a smallest k-chromatic graph forced by every
colouring. It has at most n vertices and every smaller subgraph loses
chromatic number. Thus only these critical graphs need avoiding colourings.
Finite Ramsey existence ensures the natural infimum really is a forcing order.
-/

namespace OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1

open SimpleGraph Filter

/-- Ordinary finite diagonal Ramsey existence for cliques. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ C : SimpleGraph (Fin n),
    completeGraph (Fin m) ⊑ C ∨ completeGraph (Fin m) ⊑ Cᶜ

/-- Avoidance on hosts at least as large as the critical graph. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
    (j + 2) ^ k * n ≤ (j + 1) ^ k * diagonalRamsey k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) → Fintype.card V ≤ n →
      (∀ (W : Type) [Fintype W] (F : SimpleGraph W), F ⊑ G →
        Fintype.card W < Fintype.card V → F.chromaticNumber ≠ (k : ℕ∞)) →
      ∃ C : SimpleGraph (Fin n), ¬ G ⊑ C ∧ ¬ G ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R2.H2 := by
  classical
  intro h1 h2 j
  filter_upwards [h2 j] with k avoid
  intro V inst G hG
  by_contra! bad
  let n := diagonalGraphRamsey G
  have forced : ∀ C : SimpleGraph (Fin n), G ⊑ C ∨ G ⊑ Cᶜ := by
    have incl : G ⊑ completeGraph (Fin (Fintype.card V)) :=
      ⟨⟨⟨Fintype.equivFin V, fun {_ _} h => by
        simpa [completeGraph] using (Fintype.equivFin V).injective.ne (G.ne_of_adj h)⟩,
        (Fintype.equivFin V).injective⟩⟩
    have ex : {r : ℕ | ∀ C : SimpleGraph (Fin r), G ⊑ C ∨ G ⊑ Cᶜ}.Nonempty := by
      obtain ⟨r, hr⟩ := h1 (Fintype.card V)
      exact ⟨r, fun C => (hr C).imp incl.trans incl.trans⟩
    exact Nat.sInf_mem ex
  let P : ℕ → Prop := fun m => ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
    Fintype.card W = m ∧ F.chromaticNumber = (k : ℕ∞) ∧
    ∀ C : SimpleGraph (Fin n), F ⊑ C ∨ F ⊑ Cᶜ
  have ex : ∃ m, P m := ⟨_, V, inst, G, rfl, hG, forced⟩
  obtain ⟨W, iw, F, size, chi, forceF⟩ := Nat.find_spec ex
  have bound : Fintype.card W ≤ n := by
    rcases forceF ⊥ with h | h <;> obtain ⟨f⟩ := h <;>
      simpa using Fintype.card_le_of_injective _ f.injective
  have crit : ∀ (U : Type) [Fintype U] (D : SimpleGraph U), D ⊑ F →
      Fintype.card U < Fintype.card W → D.chromaticNumber ≠ (k : ℕ∞) := by
    intro U iu D sub lt eq
    rw [size] at lt
    exact Nat.find_min ex lt ⟨U, iu, D, rfl, eq, fun C =>
      (forceF C).imp sub.trans sub.trans⟩
  obtain ⟨C, red, blue⟩ := avoid n bad W F chi bound crit
  exact (forceF C).elim red blue

end OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1
