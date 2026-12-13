import OMAReductions.R_Erdos683_erdos_683_variant_exp_sqrt_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1_H2_R1.H1 := by
  intro C _
  refine ⟨max 16 (2 * C), ?_⟩
  intro t ht
  obtain ⟨ht16, hC⟩ := max_le_iff.mp ht
  have growth (n : ℕ) (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h : (8 * (n + 1)) ^ 4 ≤ (9 * n) ^ 4 := by
        gcongr ?_ ^ 4
        omega
      rw [mul_pow, mul_pow] at h
      rw [pow_succ (2 : ℕ) n]
      omega
  calc
    ((t + 1) * C) ^ 2 ≤ (t * (2 * C)) ^ 2 := by
      gcongr ?_ ^ 2
      nlinarith
    _ ≤ (t * t) ^ 2 := by gcongr
    _ = t ^ 4 := by ring
    _ ≤ 2 ^ t := growth t ht16
