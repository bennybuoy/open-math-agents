import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R4_H2_R2.H2 := by
  intro k
  induction k with
  | zero =>
    intro r hr
    refine ⟨0, ?_⟩
    intro s f hs _
    simpa [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)] using hr
  | succ k ih =>
    intro r hr
    let q := (1 + r) / 2
    have hq : 1 < q := by dsimp [q]; linarith
    have hgap : 0 < r - q := by dsimp [q]; linarith
    obtain ⟨M, hM⟩ := ih q hq
    obtain ⟨N, hN⟩ := exists_nat_gt (q / (r - q))
    refine ⟨max M N, ?_⟩
    intro s f hs hf
    rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simpa [he] using hr
    have hfi : (N : ℚ) < f i := by
      exact_mod_cast (max_lt_iff.mp (hf i hi)).2
    have hp : 0 < (f i : ℚ) := lt_of_le_of_lt (by positivity) hfi
    have hrest := hM (s.erase i) f (by rw [Finset.card_erase_of_mem hi]; omega)
      (fun j hj => (max_lt_iff.mp (hf j (Finset.mem_of_mem_erase hj))).1)
    rw [← Finset.mul_prod_erase s _ hi]
    apply lt_trans (mul_lt_mul_of_pos_left hrest (by positivity))
    rw [add_mul, one_mul, inv_mul_eq_div]
    exact (lt_sub_iff_add_lt'.mp ((div_lt_iff₀ hp).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hgap).mp (hN.trans hfi))))
