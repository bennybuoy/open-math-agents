import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2_H1_R1

open Filter Finset Real

private theorem band_bound (s : Finset ℕ) (L U : ℝ) (hLU : L ≤ U)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ L ≤ log p ∧ log p ≤ U) :
    (∑ p ∈ s, log p / p) ≤ 6 + 12 * (U - L) := by
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [sum_empty]; linarith
    let m := s.max' hn
    have hm : m ∈ s := s.max'_mem hn
    have mp := (hs m hm).1.pos
    have hM : (0 : ℝ) < m := by exact_mod_cast mp
    let t := s.filter fun p : ℕ => (p : ℝ) ≤ m / (2 : ℝ)
    have ts : t ⊂ s := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have := (mem_filter.mp (h hm)).2
      linarith
    have top : (∑ p ∈ s \ t, log p / p) ≤ 6 := by
      have sub : s \ t ⊆ (Ioc 0 ⌊(m : ℝ)⌋₊).filter Nat.Prime := by
        intro p hp
        have h := (mem_sdiff.mp hp).1
        have pr := (hs p h).1
        rw [Nat.floor_natCast]
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos, s.le_max' p h⟩, pr⟩
      calc
        _ ≤ ∑ p ∈ s \ t, log p / ((m : ℝ) / 2) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨h, ht⟩ := mem_sdiff.mp hp
          have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (hs p h).1.one_le)
          exact div_le_div_of_nonneg_left hl (by positivity)
            (le_of_not_ge fun he => ht (mem_filter.mpr ⟨h, he⟩))
        _ ≤ Chebyshev.theta m / ((m : ℝ) / 2) := by
          rw [← sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg sub
          intro p hp _
          exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
        _ ≤ 6 := by
          apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) / 2)).2
          apply (Chebyshev.theta_le_log4_mul_x hM.le).trans
          nlinarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) hM.le]
    rw [← sum_sdiff ts.1]
    rcases t.eq_empty_or_nonempty with ht | ⟨q,hq⟩
    · rw [ht, sum_empty, add_zero]
      rw [ht] at top
      linarith
    have low : ∀ p ∈ t, Nat.Prime p ∧ L ≤ log p ∧ log p ≤ U - 1/2 := by
      intro p hp
      obtain ⟨h, he⟩ := mem_filter.mp hp
      obtain ⟨pr, hl, _⟩ := hs p h
      refine ⟨pr, hl, ?_⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast pr.pos
      apply (log_le_log hp0 he).trans
      rw [log_div hM.ne' (by norm_num)]
      linarith [(hs m hm).2.2, one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := ih t ts (U - 1/2) ((low q hq).2.1.trans (low q hq).2.2) low
    linarith

theorem OMA.solution : OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2_H1_R1.H3 := by
  intro ε he
  let d := min (1/4 : ℝ) (ε / 96)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/4 := min_le_left _ _
  have hd2 : d ≤ ε/96 := min_le_right _ _
  refine ⟨d, hd, ?_⟩
  have ht : Tendsto (fun x : ℕ => log x) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (48 / ε)), eventually_ge_atTop 2] with x hx hx2
  change 48 / ε ≤ log x at hx
  have xp : (1:ℝ) < x := by exact_mod_cast hx2
  have xl := log_pos xp
  let s := (range (x + 1)).filter fun q => q.Prime ∧ q ^ 2 ≤ x ∧
    (x : ℝ) ^ (1 / 2 - d) ≤ q
  have hs : ∀ q ∈ s, Nat.Prime q ∧ (1/2 - d) * log x ≤ log q ∧ log q ≤ 1/2 * log x := by
    intro q hq
    obtain ⟨_, pr, sq, lo⟩ := mem_filter.mp hq
    have qp : (0:ℝ) < q := by exact_mod_cast pr.pos
    refine ⟨pr, ?_, ?_⟩
    · rw [← log_rpow (by linarith : (0:ℝ) < x)]
      exact log_le_log (by positivity) lo
    · have h := log_le_log (by positivity : (0:ℝ) < (q:ℝ)^2)
        (by exact_mod_cast sq : (q:ℝ)^2 ≤ x)
      rw [log_pow] at h
      push_cast at h
      linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < log x / 4)
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ s, log q / q := by
      apply sum_le_sum
      intro q hq
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [(hs q hq).2.1]
    _ ≤ _ := (band_bound s _ _ (by nlinarith [mul_pos hd xl]) hs).trans (by
      nlinarith [(div_le_iff₀ he).mp hx, mul_le_mul_of_nonneg_right hd2 xl.le])
