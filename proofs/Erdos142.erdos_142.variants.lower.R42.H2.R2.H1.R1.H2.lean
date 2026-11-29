import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1.H2 := by
  classical
  intro A C h
  let f := A.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  have hf (n : ℕ) : 0 ≤ f n := by
    simp only [f, Set.indicator_apply]
    split <;> positivity
  have hC := h 0 ∅ (by simp) (by simp)
  simp at hC
  have block (j : ℕ) :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j+1)), f n ≤ C / ((j : ℝ)+1)^2 := by
    let I := Finset.Ico (2 ^ j) (2 ^ (j+1))
    let S := I.filter (fun n => n ∈ A)
    have hc := h j S (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
    calc
      _ = ∑ n ∈ S, (n : ℝ)⁻¹ := by
        simp [S, I, Finset.sum_filter, f, Set.indicator_apply]
      _ ≤ ∑ _n ∈ S, ((2 : ℝ)^j)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hl : 2 ^ j ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        apply inv_anti₀ (by positivity)
        exact_mod_cast hl
      _ = (S.card : ℝ) / (2 : ℝ)^j := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        exact hc
  have dyadicBound (j : ℕ) : ∑ n ∈ Finset.range (2^j), f n ≤
      2*C - 2*C/((j : ℝ)+1) := by
    induction j with
    | zero => simp [f, Set.indicator_apply]
    | succ j ih =>
      have splitSum := Finset.sum_range_add_sum_Ico f
        (show 2^j ≤ 2^(j+1) by simp [pow_succ])
      have step := add_le_add ih (block j)
      rw [splitSum] at step
      apply step.trans
      push_cast
      have hp : 0 < (j : ℝ)+1 := by positivity
      have hq : 0 < (j : ℝ)+1+1 := by positivity
      field_simp
      nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) j),
        mul_nonneg (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) j)) (le_of_lt hp)]
  apply summable_of_sum_range_le hf (c := 2*C)
  intro n
  calc
    _ ≤ ∑ k ∈ Finset.range (2^n), f k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_mono
        exact (Nat.lt_two_pow_self).le
      · exact fun k _ _ => hf k
    _ ≤ _ := (dyadicBound n).trans (sub_le_self _ (by positivity))
