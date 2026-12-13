import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1

open EuclideanGeometry Filter Finset Erdos103
open scoped Classical Topology
open OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1

namespace OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1_H2_R2

/- Fix the relative positions of diameter partners. On this subspace of
velocities, the unit contacts give linear inequalities. If these allow
only translations, their positive cone represents every balanced pair load. -/

/-- Finite Farkas lemma on the subspace of tied velocities.
One can restrict velocities to A and extend by zero. -/
def H1 : Prop :=
  ∀ A : Finset ℝ²,
    (∀ v : ℝ² → ℝ², (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) →
      (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (v x - v y) (x - y)) →
      ∀ p ∈ A, ∀ q ∈ A, v p = v q) → (∀ p ∈ A, ∀ q ∈ A, ∀ u : ℝ², ∃ w : ℝ² × ℝ² → ℝ,
    (∀ e ∈ ((A ×ˢ A).filter fun e => dist e.1 e.2 = 1), 0 ≤ w e) ∧
    ∀ v : ℝ² → ℝ², (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) →
      inner ℝ u (v p - v q) =
        ∑ e ∈ ((A ×ˢ A).filter fun e => dist e.1 e.2 = 1), w e * inner ℝ (v e.1 - v e.2) (e.1 - e.2))

/-- Remaining packing problem for configurations supporting all pair loads. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∀ B ∈ separatedSets (n + 1),
      Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)) →
    (∀ X : Finset ℝ², IsMinimiser n X → ∀ p ∈ X, ∀ v : ℝ², v ≠ 0 →
      (∃ q ∈ X, dist p q = 1 ∧ 0 < inner ℝ v (q - p)) ∨
      (∃ r ∈ X, dist p r = Metric.diam (X : Set ℝ²) ∧ inner ℝ v (r - p) ≤ 0)) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ u : ℝ², ∃ w : ℝ² × ℝ² → ℝ,
    (∀ e ∈ ((A ×ˢ A).filter fun e => dist e.1 e.2 = 1), 0 ≤ w e) ∧
    ∀ v : ℝ² → ℝ², (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) →
      inner ℝ u (v p - v q) =
        ∑ e ∈ ((A ×ˢ A).filter fun e => dist e.1 e.2 = 1), w e * inner ℝ (v e.1 - v e.2) (e.1 - e.2)) → ∃ B : Finset ℝ², IsMinimiser n B ∧ ¬ Congruent A B

section Proof

theorem dist_move_sq_aux (p q a b : ℝ²) (t : ℝ) :
    dist (p + t • (a - b)) q = dist (p + t • a) (q + t • b) := by
  rw [dist_eq_norm, dist_eq_norm, smul_sub, show p + (t • a - t • b) - q =
    p + t • a - (q + t • b) by abel]

theorem avoid (p q a b : ℝ²) (hab : a ≠ b) (d : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (p + t • a) (q + t • b) ≠ d := by
  by_cases h : dist p q = d
  · subst d
    let c := 2 * inner ℝ (a - b) (q - p)
    let k := ‖a - b‖ ^ 2
    have hk : 0 < k := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) 2
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t * k ≠ c := by
      by_cases hc : c = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hc ▸ (mul_pos (show 0 < t from ht) hk).ne'
      · have hc' : ContinuousWithinAt (fun t : ℝ => t * k) (Set.Ioi 0) 0 := by fun_prop
        exact hc'.tendsto.eventually (eventually_ne_nhds (by simpa using Ne.symm hc))
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
    intro eq
    apply ht
    apply mul_left_cancel₀ (show 0 < t from ht0).ne'
    rw [← dist_move_sq_aux p q a b t] at eq
    have hs := dist_move_sq p q (a - b) t
    rw [eq] at hs
    dsimp [k,c]
    linarith
  · have hc : ContinuousWithinAt (fun t : ℝ => dist (p + t • a) (q + t • b))
        (Set.Ioi 0) 0 := by fun_prop
    exact hc.tendsto.eventually (eventually_ne_nhds (by simpa using h))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1.H2 := by
  intro dual core
  filter_upwards [core] with n hn A hA jump block
  by_contra bad
  apply bad
  apply hn A hA jump block
  apply dual
  intro v tied unit p hp q hq
  by_contra hpq
  let f (t : ℝ) (x : ℝ²) := x + t • v x
  let D := Metric.diam (A : Set ℝ²)
  have bounds : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ A, ∀ y ∈ A,
      x ≠ y → 1 ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D := by
    refine (eventually_all_finset A).mpr fun x hx =>
      (eventually_all_finset A).mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h => (h hxy).elim
    have hc : ContinuousWithinAt (fun t : ℝ => dist (f t x) (f t y)) (Set.Ioi 0) 0 := by
      unfold f
      fun_prop
    have lo : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ dist (f t x) (f t y) := by
      rcases (sep_dist hA.1 hx hy hxy).eq_or_lt with h|h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hu := unit x hx y hy h.symm
        have hs := dist_move_sq x y (v x - v y) t
        rw [dist_move_sq_aux, ← h, show y - x = -(x - y) by abel, inner_neg_right] at hs
        apply le_of_sq_le dist_nonneg
        unfold f
        nlinarith [mul_nonneg (show 0 < t from ht).le hu,
          mul_nonneg (sq_nonneg t) (sq_nonneg ‖v x - v y‖)]
      · exact (hc.tendsto.eventually (lt_mem_nhds (by simpa [f] using h))).mono
          fun _ ht => le_of_lt ht
    have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t x) (f t y) ≤ D := by
      have hd : dist x y ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
      rcases hd.eq_or_lt with h|h
      · refine Eventually.of_forall fun t => ?_
        unfold f
        rw [tied x hx y hy h, dist_add_right]
        exact h.le
      · exact (hc.tendsto.eventually (gt_mem_nhds (by simpa [f] using h))).mono
          fun _ ht => le_of_lt ht
    exact (lo.and hi).mono fun _ ht _ => ht
  have fresh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ A, ∀ y ∈ A,
      dist (f t p) (f t q) ≠ dist x y :=
    (eventually_all_finset A).mpr fun x _ =>
      (eventually_all_finset A).mpr fun y _ => avoid p q _ _ hpq _
  obtain ⟨t,ht,hnov⟩ := (bounds.and fresh).exists
  have inj : Set.InjOn (f t) (A : Set ℝ²) := by
    intro x hx y hy he
    by_contra h
    have hh := (ht x hx y hy h).1
    rw [he, dist_self] at hh
    exact one_pos.not_ge hh
  let B := A.image (f t)
  have sep : B ∈ separatedSets n := by
    refine mk_sep ((card_image_of_injOn inj).trans hA.1.1) ?_
    intro u hu w hw huw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact (ht x hx y hy (fun e => huw (congrArg (f t) e))).1
  have diam : Metric.diam (B : Set ℝ²) ≤ D := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro u hu w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show u ∈ A.image (f t) from hu)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show w ∈ A.image (f t) from hw)
    by_cases h : x = y
    · rw [h,dist_self]
      exact Metric.diam_nonneg
    exact (ht x hx y hy h).2
  apply bad
  refine ⟨B,⟨sep,fun _ h => diam.trans (hA.2 h)⟩,?_⟩
  rintro ⟨e,he⟩
  have lift (x : ℝ²) (hx : x ∈ A) : f t x ∈ e '' (A : Set ℝ²) := by
    rw [he]
    exact mem_image_of_mem _ hx
  obtain ⟨x,hx,ex⟩ := lift p hp
  obtain ⟨y,hy,ey⟩ := lift q hq
  apply hnov x hx y hy
  rw [← ex,← ey,e.isometry.dist_eq]

end Proof

end OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1_H2_R2
