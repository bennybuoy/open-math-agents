import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1.H1 := by
  intro C ε hε
  -- Enlarge the dilation to C + 1 so the endpoint always grows with a.
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨d, hd⟩ := eventually_atTop.1
    (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((log 4 + 1) * (↑(C + 1 : ℕ) : ℝ) / ε)))
  obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (max b d))
  refine ⟨A, ?_⟩
  intro a ha S hS
  let n := (C + 1) * a
  have hn : max 1 (max b d) < (n : ℝ) := by
    apply hA.trans_le
    exact_mod_cast ha.trans (Nat.le_mul_of_pos_left a (Nat.succ_pos C))
  obtain ⟨h1, hbd⟩ := max_lt_iff.mp hn
  obtain ⟨hbn, hdn⟩ := max_lt_iff.mp hbd
  have hs : S ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hpr, hle⟩ := hS p hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.mul_le_mul_right a (Nat.le_succ C)), hpr⟩
  have hc := Finset.card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  have hπ := hb n hbn.le
  rw [Nat.floor_natCast] at hπ
  refine le_trans (Nat.cast_le.mpr hc) (hπ.trans ?_)
  rw [div_le_iff₀ (Real.log_pos h1)]
  have hl := (div_le_iff₀ hε).mp (hd n hdn.le)
  conv_lhs => rw [show (n : ℝ) = ↑(C + 1 : ℕ) * (a : ℝ) from Nat.cast_mul _ _, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg a)).trans_eq (by ring)
