import OMAReductions.R_Erdos462_erdos_462_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R2_H2_R1.H1 := by
  intro p q hp hq hpq
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  have h : (p * q).minFac.Prime :=
    Nat.minFac_prime (ne_of_gt (hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)))
  rcases h.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hd | hd
  · rw [(hp.eq_one_or_self_of_dvd _ hd).resolve_left h.ne_one]
  · rw [(hq.eq_one_or_self_of_dvd _ hd).resolve_left h.ne_one]
    exact hpq
