import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1

/-! A pigeonhole bound for the density of a monochromatic fiber. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1.H1 := by
  classical
  intro C
  have hlim : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (4 * C), eventually_ge_atTop (2 : ℕ)] with N hC hN
  intro c hc
  let s := Finset.Icc 1 N
  let t := s.image c
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : s.card = N := by simp [s, Nat.card_Icc]
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  let D := 4 * log (N : ℝ) ^ 3
  have hD : 0 < D := by dsimp [D]; positivity
  have havg : t.card • ((N : ℝ) / D) ≤ (s.card : ℝ) := by
    rw [nsmul_eq_mul, hcard]
    calc
      _ ≤ D * ((N : ℝ) / D) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  obtain ⟨z, _, hz⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun x hx => Finset.mem_image_of_mem c hx) (hs.image c) havg
  let A := s.filter (fun x => c x = z)
  refine ⟨z, A, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  change (N : ℝ) / D ≤ (A.card : ℝ) at hz
  calc
    C ≤ log (N : ℝ) / 4 := by linarith
    _ = ((N : ℝ) / D) / N * log (N : ℝ) ^ 4 := by
      dsimp [D]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz hpos.le) (by positivity)
