import OMAReductions.R_Erdos517_erdos_517_R1_H2_R1

/-! Jensen's formula and uniform approximation on zero-free circles. -/

open Filter MeasureTheory Metric Real MeromorphicOn

private theorem mean_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hz : {x | g x = 0}.Finite) :
    ∃ d : ℕ, ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      (∀ x ∈ sphere (0 : ℂ) (exp t), g x ≠ 0) ∧
      circleAverage (fun x => log ‖g x‖) 0 (exp t) ≤ C + (d : ℝ) * t := by
  classical
  let s := hz.toFinset.erase 0
  let m := fun x : ℂ => ((meromorphicOrderAt g x).untop₀ : ℝ)
  obtain ⟨d, hd⟩ := exists_nat_gt ((∑ x ∈ s, m x) + m 0)
  refine ⟨d, (∑ x ∈ s, m x * log ‖(0 : ℂ) - x‖⁻¹) +
    log ‖meromorphicTrailingCoeffAt g 0‖, ?_⟩
  obtain ⟨r, hr⟩ := hz.isBounded.subset_ball 0
  filter_upwards [(tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop r)] with t ht
  change r < exp t at ht
  have hp := exp_pos (t : ℝ)
  have ha : AnalyticOnNhd ℂ g (closedBall 0 |exp t|) := fun x _ => hg.analyticAt x
  have inside (x : ℂ) (hx : g x = 0) : dist x 0 < exp t :=
    lt_trans (mem_ball.mp (hr hx)) ht
  refine ⟨fun x hx h => (inside x h).ne (mem_sphere.mp hx), ?_⟩
  rw [ha.meromorphicOn.circleAverage_log_norm hp.ne', log_exp,
    ha.meromorphicOn.divisor_apply (by simp [hp.le] : (0 : ℂ) ∈ closedBall 0 |exp t|),
    finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · have he : ∀ x ∈ s, (divisor g (closedBall 0 |exp t|) x : ℝ) *
        log (exp t * ‖(0 : ℂ) - x‖⁻¹) =
        m x * log ‖(0 : ℂ) - x‖⁻¹ + m x * t := by
      intro x hx
      obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
      have hzero : g x = 0 := hz.mem_toFinset.mp hx'
      rw [ha.meromorphicOn.divisor_apply (show x ∈ closedBall 0 |exp t| by
        rw [abs_of_pos hp]; exact mem_closedBall.mpr (inside x hzero).le),
        log_mul hp.ne' (by simp [hne]), log_exp]
      unfold m
      ring
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_mul]
    change _ + m 0 * (t : ℝ) + _ ≤ _
    linarith [mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α := ℝ) t)]
  · intro x hx
    by_cases h : x = 0
    · subst x
      simp [Function.mem_support] at hx
    refine Finset.mem_erase.mpr ⟨h, hz.mem_toFinset.mpr ?_⟩
    change g x = 0
    by_contra hn
    by_cases hb : x ∈ closedBall (0 : ℂ) |exp t|
    · simp [Function.mem_support, ha.divisor_apply hb,
        (hg.analyticAt x).analyticOrderAt_eq_zero.mpr hn] at hx
    · simp at hb
      simp [Function.mem_support, divisor_def, hb] at hx

theorem OMA.solution : OMA.R_Erdos517_erdos_517_R1_H2_R1.H1 := by
  intro f n a _ hf w hfin
  let P := fun (N : ℕ) (x : ℂ) => ∑ j ∈ Finset.range N, a j * x ^ n j
  have uni (R : ℝ) : TendstoUniformlyOn P f atTop (closedBall 0 R) := by
    have eq : f = fun x => ∑' j, a j * x ^ n j := funext fun x => (hf x).tsum_eq.symm
    rw [eq]
    refine tendstoUniformlyOn_tsum_nat (f := fun j x => a j * x ^ n j)
      (hf (R : ℂ)).summable.norm ?_
    intro j x hx
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((mem_closedBall_zero_iff.mp hx).trans (le_abs_self R)) _) (norm_nonneg _)
  have dp (N : ℕ) : Differentiable ℂ (P N) := by unfold P; fun_prop
  have df : Differentiable ℂ f := by
    intro x
    have hu := (uni (‖x‖ + 1)).mono ball_subset_closedBall
    exact (hu.tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun N => (dp N).differentiableOn) isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (by simp))
  let g := fun x => f x - w
  have dg : Differentiable ℂ g := df.sub (differentiable_const w)
  obtain ⟨d, C, hc⟩ := mean_bound dg (by simpa [g, sub_eq_zero] using hfin)
  refine ⟨d, C + log 2, ?_⟩
  filter_upwards [hc] with t ht
  let R := exp (t : ℝ)
  have hp : 0 < R := exp_pos _
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn
    ⟨(R : ℂ), by simp [abs_of_pos hp]⟩ dg.continuous.norm.continuousOn
  have pos : 0 < ‖g y‖ := norm_pos_iff.mpr (ht.1 y hy)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uni R) _ pos] with N hN
  let q := fun x => P N x - w
  have close (x : ℂ) (hx : x ∈ sphere (0 : ℂ) R) : ‖g x - q x‖ < ‖g x‖ := by
    have h := hN x (sphere_subset_closedBall hx)
    rw [dist_eq_norm] at h
    simpa only [g, q, sub_sub_sub_cancel_right] using h.trans_le (hmin hx)
  have nq (x : ℂ) (hx : x ∈ sphere (0 : ℂ) R) : q x ≠ 0 := by
    intro he
    simpa [he] using close x hx
  have iq : CircleIntegrable (fun x => log ‖q x‖) 0 R :=
    ContinuousOn.circleIntegrable hp.le
      (((dp N).continuous.sub continuous_const).norm.continuousOn.log
        fun x hx => norm_ne_zero_iff.mpr (nq x hx))
  have ig : CircleIntegrable (fun x => log ‖g x‖) 0 R :=
    ContinuousOn.circleIntegrable hp.le (dg.continuous.norm.continuousOn.log
      fun x hx => norm_ne_zero_iff.mpr (ht.1 x hx))
  have ic : CircleIntegrable (fun _ => log 2) 0 R :=
    ContinuousOn.circleIntegrable hp.le continuousOn_const
  refine (circleAverage_mono iq (ic.add ig) ?_).trans ?_
  · intro x hx
    rw [abs_of_pos hp] at hx
    change log ‖q x‖ ≤ log 2 + log ‖g x‖
    rw [← log_mul (by norm_num) (norm_ne_zero_iff.mpr (ht.1 x hx))]
    apply log_le_log (norm_pos_iff.mpr (nq x hx))
    rw [two_mul]
    apply sub_le_iff_le_add.mp
    exact (norm_sub_norm_le (q x) (g x)).trans
      ((norm_sub_rev _ _).le.trans (close x hx).le)
  · rw [circleAverage_add ic ig, circleAverage_const]
    unfold R
    linarith [ht.2]
