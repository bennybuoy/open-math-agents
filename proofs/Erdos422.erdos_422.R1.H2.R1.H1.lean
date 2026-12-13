import OMAReductions.R_Erdos422_erdos_422_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R1_H2_R1.H1 := by
  intro g k block step i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro lo
    by_cases hi : i ≤ 16 * k
    · exact block i lo hi
    obtain ⟨a, b, earlier, eq⟩ := step i (Nat.lt_of_not_ge hi)
    rw [eq]
    rcases earlier with ⟨ha, lt⟩ | ⟨hb, lt⟩
    · exact lt_of_lt_of_le (ih a lt ha) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le (ih b lt hb) (Nat.le_add_left _ _)
