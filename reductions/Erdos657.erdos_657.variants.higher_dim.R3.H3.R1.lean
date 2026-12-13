import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R3

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R3_H3_R1

open Finset
open scoped EuclideanGeometry Classical RealInnerProductSpace

-- An incidence estimate for the paraboloid lift x ↦ (x, ‖x‖²).
-- If all affine hyperplane sections are sparse, distance energy is subcubic.
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, ∃ C N : ℕ, 0 < C ∧
  ∀ A : Finset (ℝ^(k + 1)), N ≤ A.card → (A : Set (ℝ^(k + 1))).IsIsoscelesFree →
    (∀ a : ℝ, ∀ b : ℝ^(k + 1), ∀ d : ℝ, a ≠ 0 ∨ b ≠ 0 →
      C * (A.filter fun x => a * ‖x‖ ^ 2 + ⟪x, b⟫ = d).card < A.card) →
    t * (∑ r ∈ distanceSet A, (A.offDiag.filter fun p => dist p.1 p.2 = r).card ^ 2) < A.card ^ 3

-- Parametrize finite subsets of an affine hyperplane in intrinsic coordinates.
def H2 : Prop := ∀ k : ℕ, ∀ b : ℝ^(k + 1), b ≠ 0 → ∀ d : ℝ,
  ∀ S : Finset (ℝ^(k + 1)), (∀ x ∈ S, ⟪x, b⟫ = d) →
  ∃ B : Finset (ℝ^k), ∃ g : (ℝ^k) → (ℝ^(k + 1)), Isometry g ∧
    (∀ x ∈ B, g x ∈ S) ∧ S.card = B.card

lemma moment {X : Type} [MetricSpace X] (A : Finset X) :
    A.offDiag.card ^ 2 ≤ distinctDistances A * (∑ r ∈ distanceSet A, (A.offDiag.filter fun p => dist p.1 p.2 = r).card ^ 2) := by
  let f : X × X → ℝ := fun p => dist p.1 p.2
  let m := fun r => (A.offDiag.filter fun p => f p = r).card
  have h : ∑ r ∈ distanceSet A, m r = A.offDiag.card := by
    unfold m
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun p hp => mem_image_of_mem f hp
  have hcs := sum_mul_sq_le_sq_mul_sq (distanceSet A) (fun _ => (1 : ℕ)) m
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, h] at hcs
  exact hcs

lemma many {X : Type} [MetricSpace X] (A : Finset X) (s : ℕ) (hn : 2 ≤ A.card)
    (hd : distinctDistances A ≤ s * A.card) : A.card ^ 3 ≤ 4 * s * (∑ r ∈ distanceSet A, (A.offDiag.filter fun p => dist p.1 p.2 = r).card ^ 2) := by
  have he : A.card ^ 2 ≤ 2 * A.offDiag.card := by
    rw [offDiag_card, pow_two]
    have := Nat.mul_le_mul_right A.card hn
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card by omega)
  calc
    A.card * A.card ^ 3 = (A.card ^ 2) ^ 2 := by ring
    _ ≤ (2 * A.offDiag.card) ^ 2 := Nat.pow_le_pow_left he 2
    _ = 4 * A.offDiag.card ^ 2 := by ring
    _ ≤ 4 * (s * A.card * (∑ r ∈ distanceSet A, (A.offDiag.filter fun p => dist p.1 p.2 = r).card ^ 2)) :=
      Nat.mul_le_mul_left 4 ((moment A).trans (Nat.mul_le_mul_right _ hd))
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_variants_higher_dim_R3.H3 := by
  intro hE hP k hk s
  obtain ⟨C, N, hC, h⟩ := hE k hk (4 * s)
  refine ⟨C, max N 2, hC, fun A hn hf hd => ?_⟩
  have hbad := mt (h A (le_trans (le_max_left _ _) hn) hf)
    (not_lt_of_ge (many A s (le_trans (le_max_right _ _) hn) hd))
  push Not at hbad
  obtain ⟨a, b, d, hab, hs⟩ := hbad
  let S := A.filter fun x => a * ‖x‖ ^ 2 + ⟪x, b⟫ = d
  have sub : S ⊆ A := filter_subset _ _
  have eqn (x : ℝ^(k + 1)) (hx : x ∈ S) : a * ‖x‖ ^ 2 + ⟪x, b⟫ = d :=
    (mem_filter.mp hx).2
  by_cases ha : a = 0
  · obtain ⟨B, g, hg, hm, hc⟩ := hP k b (hab.resolve_left (not_not.mpr ha)) d S
      (fun x hx => by simpa [ha] using eqn x hx)
    exact Or.inr ⟨B, g, hg, fun x hx => sub (hm x hx), hc ▸ (show A.card ≤ C * S.card from hs)⟩
  · let c := (-1 / (2 * a)) • b
    refine Or.inl ⟨S, sub, hs, c, Real.sqrt (d / a + ‖c‖ ^ 2), fun x hx => ?_⟩
    have e : dist x c ^ 2 = d / a + ‖c‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, ← eqn x hx]
      unfold c
      rw [real_inner_smul_right]
      field_simp
      <;> ring
    rw [← e, Real.sqrt_sq dist_nonneg]

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R3_H3_R1
