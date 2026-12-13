import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R2.H1 := by
  intro k d m r s x y hd hm hr hs hxl hxu hyl hyu he
  have hx : x < m := lt_of_le_of_lt (hxu.trans (Nat.mul_le_mul_right _ hr)) hm
  have hy : y < m := lt_of_le_of_lt (hyu.trans (Nat.mul_le_mul_right _ hs)) hm
  have hxy : x = y := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using
      congrArg ZMod.val he
  have gap (a b : ℕ) (hab : a < b) (hb : b ≤ k) :
      a * ((k + 1) * d) < b * (k * d) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ hd
    calc
      a * (k + 1) = a * k + a := Nat.mul_succ _ _
      _ < a * k + k := Nat.add_lt_add_left (hab.trans_le hb) _
      _ = (a + 1) * k := (Nat.succ_mul _ _).symm
      _ ≤ b * k := Nat.mul_le_mul_right k hab
  subst y
  exact le_antisymm (le_of_not_gt fun h => (gap s r h hr).not_ge (hxl.trans hyu))
    (le_of_not_gt fun h => (gap r s h hs).not_ge (hyl.trans hxu))
