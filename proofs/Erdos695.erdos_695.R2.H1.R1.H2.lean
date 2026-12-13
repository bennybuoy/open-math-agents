import OMAReductions.R_Erdos695_erdos_695_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos695_erdos_695_R2_H1_R1.H2 := by
  intro g j D h0 hmono
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have prev := ih (fun t ht => hmono t (Nat.lt_succ_of_lt ht))
    rw [Finset.range_add_one, filter_insert]
    by_cases hj : D * g j ≤ g (j + 1)
    · rw [if_pos hj, card_insert_of_notMem (by simp), pow_succ']
      exact (Nat.mul_le_mul_left D prev).trans hj
    · rw [if_neg hj]
      exact prev.trans (hmono j (Nat.lt_succ_self j))
