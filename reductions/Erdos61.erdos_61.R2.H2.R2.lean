import OMAReductions.R_Erdos61_erdos_61_R2

/-!
# Erdős–Hajnal via polynomial Rödl bounds

Use reciprocal integer densities. In the sparse case a maximal independent set
covers the chosen vertices by closed neighborhoods. In the dense case use a
maximal clique and closed neighborhoods in the complement. The extra power of
the density parameter pays for the centers of these neighborhoods.
-/

namespace OMA.R_Erdos61_erdos_61_R2_H2_R2

open Filter SimpleGraph

/-- Greedy packing in either color, allowing a factor two for closed neighborhoods. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (t : ℕ),
    0 < t → t ≤ S.card → ((∀ v ∈ S, t * ((S : Set (Fin n)) ∩ G.neighborSet v).ncard ≤ S.card) ∨
         (∀ v ∈ S, t * ((S : Set (Fin n)) ∩ Gᶜ.neighborSet v).ncard ≤ S.card)) →
      t ≤ 2 * max G.indepNum G.cliqueNum

/-- Polynomial Rödl property. The exponent is uniform in the requested density. -/
def H2 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ∃ d : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) →
      ∀ t : ℕ, 2 ≤ t → ∃ S : Finset (Fin n),
        n ≤ t ^ d * S.card ∧ ((∀ v ∈ S, t * ((S : Set (Fin n)) ∩ G.neighborSet v).ncard ≤ S.card) ∨
         (∀ v ∈ S, t * ((S : Set (Fin n)) ∩ Gᶜ.neighborSet v).ncard ≤ S.card))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R2.H2 := by
  intro pack rod m H
  obtain ⟨d, hd⟩ := rod m H
  refine ⟨3 * (d + 1), by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (4 ^ (d + 1))] with n hn G hG
  let a := max G.indepNum G.cliqueNum
  have bound (t : ℕ) (ht : 2 ≤ t) (h : t ^ (d + 1) ≤ n) : t ≤ 2 * a := by
    obtain ⟨S, hs, sp⟩ := hd n G hG t ht
    apply pack n G S t (by omega) _ sp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t ^ d by positivity)
    rw [pow_succ] at h
    exact h.trans hs
  have ha : 2 ≤ a := by
    have := bound 4 (by decide) hn
    omega
  have hcube : 2 * a + 1 ≤ a ^ 3 := by
    have hsq := Nat.pow_le_pow_left ha 2
    rw [pow_succ a 2]
    have := Nat.mul_le_mul_right a hsq
    omega
  have result : n ≤ a ^ (3 * (d + 1)) := by
    rw [pow_mul]
    by_contra! h
    have := bound (2 * a + 1) (by omega)
      ((Nat.pow_le_pow_left hcube (d + 1)).trans h.le)
    omega
  rcases le_total G.indepNum G.cliqueNum with hl | hl
  · right
    simpa only [a, max_eq_right hl] using result
  · left
    simpa only [a, max_eq_left hl] using result

end OMA.R_Erdos61_erdos_61_R2_H2_R2
