import OMAReductions.R_Erdos101_erdos_101_R16_H2_R2

/-!
# Localization to four ordered parallel strips

H1 is an elementary partition problem independent of incidences. Choose a generic
linear functional and split its sorted values into k consecutive blocks differing
in size by at most one. The ordered collision count is then at most n²/k.
H2 asks only for a bound on transversals of one prescribed four-strip pattern.
The loss for summing patterns depends on k alone, chosen before the error in H2.
-/

namespace OMA.R_Erdos101_erdos_101_R16_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R16_H2_R2

/-- Equipartition along a projection, in ordered-pair form. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ S : Finset ℝ²,
    ∃ f : ℝ² → Fin k, (∃ u : ℝ² →ₗ[ℝ] ℝ, ∀ p ∈ S, ∀ q ∈ S, f p < f q → u p < u q) ∧
      ((S.offDiag.filter (fun pq => f pq.1 = f pq.2)).card : ℝ) ≤ ε * (S.card : ℝ)^2

/-- The open geometric estimate for one transversal pattern. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (f : ℝ² → Fin k) (I : Finset (Fin k))
      (D : Finset (AffineSubspace ℝ ℝ²)),
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → (∃ u : ℝ² →ₗ[ℝ] ℝ, ∀ p ∈ S, ∀ q ∈ S, f p < f q → u p < u q) →
    I.card = 4 →
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (S.filter (fun p => p ∈ L)).image f = I) →
    (D.card : ℝ) ≤ δ * (S.card : ℝ)^2

lemma collision_bound {k : ℕ} (S : Finset ℝ²) (f : ℝ² → Fin k)
    (D : Finset (AffineSubspace ℝ ℝ²))
    (hD : ∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hbad : ∀ L ∈ D, ((S.filter (fun p => p ∈ L)).image f).card ≠ 4) :
    D.card ≤ (S.offDiag.filter (fun pq => f pq.1 = f pq.2)).card := by
  let g : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun pq => line[ℝ, pq.1, pq.2]
  refine le_trans (Finset.card_le_card (t :=
    (S.offDiag.filter (fun pq => f pq.1 = f pq.2)).image g) ?_) Finset.card_image_le
  intro L hL
  have hn : ¬ Set.InjOn f (↑(S.filter (fun p => p ∈ L)) : Set ℝ²) := by
    intro hi
    exact hbad L hL ((Finset.card_image_of_injOn hi).trans (four_points (hD L hL)))
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨p, hp, q, hq, he, hne⟩ := hn
  obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr
    ⟨Finset.mem_offDiag.mpr ⟨hpS,hqS,hne⟩, he⟩, line_through (hD L hL) hpL hqL hne⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16_H2_R2.H2 := by
  intro partition transversal c hc _
  obtain ⟨k, hk⟩ := partition (c / 36) (by positivity)
  let patterns : Finset (Finset (Fin k)) := Finset.univ.powersetCard 4
  let δ := c / 36 / ((patterns.card : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := transversal k δ hd
  refine ⟨N + 1, ?_⟩
  intro S Hcen SL SR B B' hn hfree hB _ hdense
  suffices False by contradiction
  obtain ⟨f, hf, hcost⟩ := hk S
  let sigL := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun p => p ∈ L)).image f
  let bad := B.filter (fun L => (sigL L).card ≠ 4)
  let fiber := fun I : Finset (Fin k) => B.filter (fun L => sigL L = I)
  have hb : (bad.card : ℝ) ≤ c / 36 * (S.card : ℝ)^2 := by
    refine le_trans ?_ hcost
    exact_mod_cast collision_bound S f bad
      (fun L h => (hB L).mp (Finset.mem_filter.mp h).1)
      (fun L h => (Finset.mem_filter.mp h).2)
  have hsub : B ⊆ bad ∪ patterns.biUnion fiber := by
    intro L hL
    by_cases he : (sigL L).card = 4
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨sigL L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩,
          Finset.mem_filter.mpr ⟨hL,rfl⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL,he⟩)
  have hcount : B.card ≤ bad.card + ∑ I ∈ patterns, (fiber I).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hr : (B.card : ℝ) ≤ bad.card + ∑ I ∈ patterns, ((fiber I).card : ℝ) := by
    exact_mod_cast hcount
  have hs : (∑ I ∈ patterns, ((fiber I).card : ℝ)) ≤
      patterns.card * (δ * (S.card : ℝ)^2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun I hi => hN S f I (fiber I) (by omega) hfree hf
      (Finset.mem_powersetCard.mp hi).2 ?_
    intro L hL
    exact ⟨(hB L).mp (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
  have he : ((patterns.card : ℝ) + 1) * δ = c / 36 := by
    unfold δ
    field_simp
  have hsmall : (patterns.card : ℝ) * δ ≤ c / 36 := by linarith
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hp : 0 < c * (S.card : ℝ)^2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (S.card : ℝ))]

end OMA.R_Erdos101_erdos_101_R16_H2_R2_H2_R1
