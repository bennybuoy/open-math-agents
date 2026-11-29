import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1.H1 := by
  intro S f t q e ht hq hd hother
  have hc : q.Coprime (∏ r ∈ S.erase t, f r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hrt, hrS⟩ := Finset.mem_erase.mp hr
    exact hq.coprime_iff_not_dvd.mpr (hother r hrS hrt)
  apply (hc.pow_left e).dvd_of_dvd_mul_right
  rwa [Finset.mul_prod_erase S f ht]
