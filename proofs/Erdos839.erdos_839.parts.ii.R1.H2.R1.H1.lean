import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R1.H1 := by
  intro a hp ha C L _hc
  have pos (n : ℕ) : 0 < (a n : ℚ) := by
    exact_mod_cast hp.trans_le (ha.monotone (Nat.zero_le n))
  induction L with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty, add_zero, mul_one, zero_add]
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_iff₀ (pos 0)).mpr (by rw [one_mul]; exact_mod_cast hp)
  | succ L ih =>
    let n : ℕ := 2 ^ L
    have block : (C : ℚ) * (∑ i ∈ Finset.range n, (1 : ℚ) / a (n + i)) ≤
        (C : ℚ) * n / a n := by
      calc
        _ ≤ (C : ℚ) * (∑ _i ∈ Finset.range n, (1 : ℚ) / a n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro i _
          exact one_div_le_one_div_of_le (pos n)
            (by exact_mod_cast ha.monotone (Nat.le_add_right n i))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have fresh : L ∉ (Finset.range L).filter (fun k => a (2 ^ k) ≤ C * 2 ^ k) := by
      simp
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, mul_add,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : a (2 ^ L) ≤ C * 2 ^ L
    · rw [if_pos h, Finset.card_insert_of_notMem fresh]
      have small : (C : ℚ) * n / a n ≤ C := by
        apply (div_le_iff₀ (pos n)).mpr
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast ha.id_le n
      push_cast at ih ⊢
      linarith only [ih, block.trans small]
    · rw [if_neg h]
      have large : (C : ℚ) * n / a n ≤ 1 := by
        rw [div_le_iff₀ (pos n), one_mul]
        exact_mod_cast (Nat.le_of_not_ge h)
      push_cast at ih ⊢
      linarith only [ih, block.trans large]
