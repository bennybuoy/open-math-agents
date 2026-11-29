import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2.H1 := by
  intro m k hm s hs
  by_contra! hcard
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let p := s.min' hne
  have hp := hs p (s.min'_mem hne)
  have hsub : s ⊆ m.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨(hs q hq).1, (hs q hq).2.1, hm.ne'⟩
  have hd := Finset.prod_dvd_prod_of_subset s m.primeFactors (fun q => q) hsub
  have hle := Nat.le_of_dvd hm (dvd_trans hd m.prod_primeFactors_dvd)
  have hpow : p ^ s.card ≤ ∏ q ∈ s, q := by
    calc
      p ^ s.card = ∏ _q ∈ s, p := by simp
      _ ≤ ∏ q ∈ s, q := Finset.prod_le_prod' fun q hq => s.min'_le q hq
  exact (hp.2.2.not_ge) ((Nat.pow_le_pow_right hp.1.pos hcard.le).trans (hpow.trans hle))
