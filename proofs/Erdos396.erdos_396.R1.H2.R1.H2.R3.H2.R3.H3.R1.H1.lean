import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro n k
  induction k with
  | zero =>
    intro p _ hp hd
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | succ k ih =>
    intro p hk hp hd
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hlast | hprev
    · exact ⟨k, Nat.lt_succ_self k, hlast⟩
    · obtain ⟨i, hi, hpi⟩ := ih p (by omega) hp hprev
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
