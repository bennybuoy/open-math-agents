import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1

namespace OMA.R_Erdos5_erdos_5_variants_dense_R1_H2_R1

open Filter
open scoped Topology

/-- If a finite sample misses an open interval, its weighted excess is affine
there. Each summand is either zero throughout or linear throughout. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (w g : ℕ → ℝ) (x d : ℝ), 0 < d →
    (∀ i ∈ s, g i ≤ x ∨ x + 2*d ≤ g i) →
    (∑ i ∈ s, w i * max (g i - x) 0) +
      (∑ i ∈ s, w i * max (g i - (x + 2*d)) 0) =
      2 * (∑ i ∈ s, w i * max (g i - (x + d)) 0)

/-- Local input near zero. Weighted samples from successive tails have a
strictly midpoint-convex limiting excess curve on some initial interval.
The samples may be sparse and no law is required beyond that interval. -/
def H2 : Prop :=
  ∃ (c : ℝ) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (F : ℝ → ℝ),
    0 < c ∧
    (∀ m : ℕ, ∀ i ∈ s m, m ≤ i) ∧
    (∀ m i : ℕ, 0 ≤ w m i) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ c →
      Tendsto (fun m => ∑ i ∈ s m, w m i * max (Erdos5.normalizedGap i - t) 0)
        atTop (𝓝 (F t))) ∧
    ∀ x d : ℝ, 0 ≤ x → 0 < d → x + 2*d ≤ c →
      2 * F (x+d) < F x + F (x+2*d)

/-- The arithmetic propagation step only asks for closure under a single
dilation of existing limit points. -/
def H3 : Prop :=
  ∀ t : ℝ, t ∈ Erdos5.limitPointSet → 2*t ∈ Erdos5.limitPointSet

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_dense_R1.H2 := by
  intro affine samples double a b k N hb hk
  have initial_interval :
      ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < c → x ∈ Erdos5.limitPointSet := by
    obtain ⟨c, s, w, F, hc, tail, _, conv, strict⟩ := samples
    refine ⟨c, hc, ?_⟩
    intro x hx hxc
    change MapClusterPt x atTop Erdos5.normalizedGap
    rw [mapClusterPt_iff_frequently]
    intro U hU
    obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp hU
    let d : ℝ := min ε (c - x) / 2
    have hd : 0 < d := half_pos (lt_min hε (sub_pos.mpr hxc))
    have small : 2*d ≤ ε := by
      unfold d
      linarith [min_le_left ε (c - x)]
    have fit : x + 2*d ≤ c := by
      unfold d
      linarith [min_le_right ε (c - x)]
    rw [frequently_atTop]
    intro N
    by_contra! miss
    have left := (conv x hx hxc.le).add (conv (x+2*d) (by positivity) fit)
    have right := (conv (x+d) (by positivity) (by linarith)).const_mul 2
    have eq : F x + F (x+2*d) = 2 * F (x+d) := by
      apply tendsto_nhds_unique left
      apply right.congr'
      filter_upwards [eventually_ge_atTop N] with m hm
      symm
      apply affine (s m) (w m) Erdos5.normalizedGap x d hd
      intro i hi
      rcases le_or_gt (Erdos5.normalizedGap i) x with h | h
      · exact Or.inl h
      right
      by_contra! hu
      apply miss i (hm.trans (tail m i hi))
      apply ball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      linarith
    exact (strict x d hx hd fit).ne eq.symm
  obtain ⟨c, hc, initial⟩ := initial_interval
  have B : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have K : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let x : ℝ := (a : ℝ) / b
  have X : 0 ≤ x := by unfold x; positivity
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (x / c) (by norm_num : (1 : ℝ) < 2)
  have propagate (n : ℕ) : ∀ y : ℝ, 0 ≤ y → y < 2^n * c → y ∈ Erdos5.limitPointSet := by
    induction n with
    | zero => simpa using initial
    | succ n ih =>
      intro y hy h
      rw [pow_succ] at h
      have half := ih (y / 2) (by positivity) (by linarith)
      simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using double (y / 2) half
  have cluster : MapClusterPt x atTop Erdos5.normalizedGap :=
    propagate r x X ((div_lt_iff₀ hc).mp hr)
  rw [mapClusterPt_iff_frequently] at cluster
  have hits := cluster (Metric.ball x (1 / (k : ℝ))) (Metric.ball_mem_nhds x (by positivity))
  obtain ⟨i, hi, close⟩ := frequently_atTop.mp hits (max N 2)
  refine ⟨i, by omega, by omega, ?_⟩
  have L : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  rw [Metric.mem_ball, Real.dist_eq] at close
  have bound := (lt_div_iff₀ K).mp close
  unfold Erdos5.normalizedGap x at bound
  rw [div_sub_div _ _ L.ne' B.ne', abs_div, abs_of_pos (mul_pos L B),
    div_mul_eq_mul_div, div_lt_iff₀ (mul_pos L B), one_mul, mul_comm (Real.log _) (a : ℝ),
    mul_comm (Real.log _) (b : ℝ)] at bound
  exact bound

end OMA.R_Erdos5_erdos_5_variants_dense_R1_H2_R1
