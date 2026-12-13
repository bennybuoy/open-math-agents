import OMAReductions.R_Erdos850_erdos_850_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R1_H2_R2.H1 := by
  intro A u p hA hu hp h
  rw [mul_mul_mul_comm A u A (u + p)]
  apply (Nat.exists_dvd_pow_iff (by positivity) (by positivity)).2
  intro ℓ hℓ
  obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hℓ
  refine Nat.mem_primeFactors.mpr ⟨prime, dvd_mul_of_dvd_left ?_ p, by positivity⟩
  rcases prime.dvd_mul.mp hd with ha | hb
  · exact (prime.dvd_mul.mp ha).elim id id
  · exact h ℓ prime hb
