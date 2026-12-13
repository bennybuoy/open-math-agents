import OMAReductions.R_Erdos41_erdos_41_R2_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R2_H2_R1.H1 := by
  intro x hx hB hdiv
  have upper : IsBoundedUnder (· ≤ ·) atTop x := hB
  have lower : IsBoundedUnder (· ≥ ·) atTop x := ⟨0, Eventually.of_forall (f := (atTop : Filter ℕ)) hx⟩
  have gap : liminf x atTop < limsup x atTop := by
    refine lt_of_le_of_ne (liminf_le_limsup upper lower) ?_
    intro heq
    exact hdiv ⟨_, tendsto_of_liminf_eq_limsup heq rfl upper lower⟩
  obtain ⟨a, ha, ha'⟩ := exists_between gap
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  refine ⟨a, b, hab, frequently_atTop.mp ?_, frequently_atTop.mp ?_⟩
  · exact (frequently_lt_of_lt_limsup lower.isCoboundedUnder_le hb).mono
      fun _ hn => hn.le
  · exact (frequently_lt_of_liminf_lt upper.isCoboundedUnder_ge ha).mono
      fun _ hn => hn.le
