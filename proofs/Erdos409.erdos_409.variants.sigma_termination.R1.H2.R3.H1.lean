import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R3.H1 := by
  intro m hm
  by_cases hp : m.Prime
  · left
    rw [hp.divisors, Finset.sum_insert (by simp [hm.ne]), Finset.sum_singleton]
    omega
  right
  have hpos : 0 < m := by omega
  obtain ⟨q, he⟩ := Nat.minFac_dvd m
  have hf := (Nat.minFac_prime hm.ne').one_lt
  have hle : m.minFac ≤ q := by
    have hs := Nat.minFac_sq_le_self hpos hp
    rw [sq] at hs
    exact le_of_mul_le_mul_left (hs.trans_eq he) (by omega)
  have hq : q < m := by nlinarith
  refine ⟨q, he.le.trans (by rw [sq]; exact Nat.mul_le_mul_right q hle), ?_⟩
  have hd : q ∣ m := ⟨m.minFac, he.trans (Nat.mul_comm _ _)⟩
  have sub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hpos.ne'⟩
    rcases hd' with rfl | rfl | rfl
    · exact one_dvd _
    · exact hd
    · exact dvd_refl _
  have bound := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) sub
  rw [Finset.sum_insert (by simp [hm.ne, show 1 ≠ q by omega]),
    Finset.sum_insert (by simp [hq.ne]), Finset.sum_singleton] at bound
  omega
