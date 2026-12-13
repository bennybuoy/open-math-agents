import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1

/-!
# Reduction to induced embeddings in graphs without homogeneous blocks

Use the product of the two homogeneous set parameters as an induction measure
of progress. The number of blocks is allowed to grow with the graph order.
-/

namespace OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R2

open Filter SimpleGraph
open scoped Classical

/-- Elementary packing lemma. For complete blocks choose a block of minimum
clique number and combine maximum cliques across the blocks. For anticomplete
blocks interchange clique and independence numbers. -/
def H1 : Prop :=
  (∀ G : SimpleGraph (Fin 1), 1 ≤ G.indepNum * G.cliqueNum) ∧
  ∀ (n t s : ℕ) (G : SimpleGraph (Fin n)) (b : Fin t → (Fin s ↪ Fin n)),
    2 ≤ t → 1 ≤ s → (
    (∀ i j : Fin t, i ≠ j → ∀ x y : Fin s, b i x ≠ b j y) ∧
      ((∀ i j : Fin t, i ≠ j → ∀ x y : Fin s, G.Adj (b i x) (b j y)) ∨
       (∀ i j : Fin t, i ≠ j → ∀ x y : Fin s, ¬ G.Adj (b i x) (b j y)))) →
    ∃ i : Fin t, t * ((G.comap (b i)).indepNum * (G.comap (b i)).cliqueNum) ≤
      G.indepNum * G.cliqueNum

/-- Structural embedding problem. If every homogeneous family of t blocks
has width less than n / t^d, then G contains the prescribed induced pattern. -/
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    ∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ), 2 ≤ n → ∀ G : SimpleGraph (Fin n),
      (∀ (t s : ℕ), 2 ≤ t → 1 ≤ s → s < n → ∀ b : Fin t → (Fin s ↪ Fin n),
        (
    (∀ i j : Fin t, i ≠ j → ∀ x y : Fin s, b i x ≠ b j y) ∧
      ((∀ i j : Fin t, i ≠ j → ∀ x y : Fin s, G.Adj (b i x) (b j y)) ∨
       (∀ i j : Fin t, i ≠ j → ∀ x y : Fin s, ¬ G.Adj (b i x) (b j y)))) → t ^ d * s < n) →
      ∃ g : Fin m ↪ Fin n, H = G.comap g

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R2_H2_R1.H2 := by
  intro h1 h2 m hm H hd
  obtain ⟨d, hdpos, embed⟩ := h2 m hm H hd
  have bound : ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) →
      n ≤ (G.indepNum * G.cliqueNum) ^ d := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn G free
      by_cases small : n = 1
      · subst n
        simpa using Nat.pow_le_pow_left (h1.1 G) d
      by_contra bad
      apply free
      apply embed n (by omega) G
      intro t s ht hs hsn b blocks
      obtain ⟨i, hi⟩ := h1.2 n t s G b ht hs blocks
      have subfree : ¬∃ g : Fin m ↪ Fin s, H = (G.comap (b i)).comap g := by
        rintro ⟨g, hg⟩
        exact free ⟨g.trans (b i), hg⟩
      calc
        t ^ d * s ≤ t ^ d * ((G.comap (b i)).indepNum * (G.comap (b i)).cliqueNum) ^ d :=
          Nat.mul_le_mul_left _ (ih s hsn hs _ subfree)
        _ = (t * ((G.comap (b i)).indepNum * (G.comap (b i)).cliqueNum)) ^ d :=
          (mul_pow _ _ _).symm
        _ ≤ (G.indepNum * G.cliqueNum) ^ d := Nat.pow_le_pow_left hi d
        _ < n := lt_of_not_ge bad
  refine ⟨2 * d, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn G free
  have h := bound n hn G free
  rcases le_total G.indepNum G.cliqueNum with ha | hc
  · right
    rw [pow_mul, sq]
    exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ha) d)
  · left
    rw [pow_mul, sq]
    exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) d)

end OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R2
