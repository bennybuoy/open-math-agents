import OMAReductions.R_Erdos501_erdos_501_R1_H2_R1

open MeasureTheory

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1_H2_R1.H1 := by
  intro R a n
  let S (b : ℝ) := {x : ℝ | a < x ∧ x < b ∧ R x < b}
  have hm : Monotone S := by
    intro b c h x hx
    exact ⟨hx.1, hx.2.1.trans_le h, hx.2.2.trans_le h⟩
  have hu : (⋃ b, S b) = Set.Ioi a := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨b, hx⟩
      exact hx.1
    · intro hx
      obtain ⟨b, hb⟩ := exists_gt (max x (R x))
      exact ⟨b, hx, max_lt_iff.mp hb⟩
  have h : (n : ENNReal) + 1 < volume (⋃ b, S b) := by
    rw [hu, Real.volume_Ioi]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩
  rw [hm.measure_iUnion, lt_iSup_iff] at h
  obtain ⟨b, hb⟩ := h
  obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    (ne_of_gt (lt_of_le_of_lt bot_le hb))
  exact ⟨b, hx.1.trans hx.2.1, hb⟩
