import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3_H1_R1.H2 := by
  intro u s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨1, one_pos, 0, by simp⟩
  | @insert x s _ _ ih =>
    intro h
    obtain ⟨ε, hε, N, tail⟩ := ih (fun y hy => h y (Set.mem_insert_of_mem _ hy))
    have hx := h x (Set.mem_insert x s)
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at hx
    obtain ⟨r, hr⟩ := not_forall.mp hx
    obtain ⟨hrpos, hrare⟩ := Classical.not_imp.mp hr
    obtain ⟨M, away⟩ := eventually_atTop.1 (not_frequently.mp hrare)
    refine ⟨min r ε, lt_min hrpos hε, max M N, ?_⟩
    intro n hn y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · apply le_trans (min_le_left _ _)
      simpa only [Metric.mem_ball, Real.dist_eq, not_lt] using away n (le_of_max_le_left hn)
    · exact (min_le_right _ _).trans (tail n (le_of_max_le_right hn) y hy)
