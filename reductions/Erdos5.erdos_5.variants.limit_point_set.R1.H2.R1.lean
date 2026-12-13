import OMAReductions.R_Erdos5_erdos_5_variants_limit_point_set_R1

namespace OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1_H2_R1

open Filter Erdos5

/-- Pintz's small interval theorem, in the index normalization. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ Set.Icc 0 c ⊆ limitPointSet

/-- A single dilation preserves positive cluster values of normalized gaps. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x ∈ limitPointSet → 2 * x ∈ limitPointSet

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1.H2 := by
  rintro ⟨c, hc, hbase⟩ hd a b k N hb hk
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cover (m : ℕ) : Set.Icc 0 ((2 : ℝ)^m * c) ⊆ limitPointSet := by
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      rintro x ⟨hx, hu⟩
      rcases hx.eq_or_lt with he | hp
      · exact hbase ⟨hx, he ▸ hc.le⟩
      rw [pow_succ] at hu
      have hhalf : x / 2 ∈ limitPointSet := ih ⟨by positivity, by linarith⟩
      simpa only [show 2 * (x / 2) = x by ring] using hd (x / 2) (by positivity) hhalf
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (((a : ℝ) / b) / c)
    (show (1 : ℝ) < 2 by norm_num)
  have hcl : MapClusterPt ((a : ℝ) / b) atTop normalizedGap :=
    cover m ⟨by positivity, ((div_lt_iff₀ hc).mp hm).le⟩
  obtain ⟨n, hn, hdist⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds _ (one_div_pos.mpr hk')))
    (max N 2)
  obtain ⟨hN, h2⟩ := max_le_iff.mp hn
  refine ⟨n, hN, h2, ?_⟩
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
  rw [Metric.mem_ball, Real.dist_eq, normalizedGap, primeGap,
    div_sub_div _ _ hl.ne' hb'.ne', abs_div, abs_of_pos (mul_pos hl hb')] at hdist
  rw [mul_comm (b : ℝ) (Real.log n)]
  simpa only [one_mul, mul_comm (Real.log (n : ℝ)) (a : ℝ)] using (div_lt_div_iff₀ (mul_pos hl hb') hk').mp hdist

end OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1_H2_R1
