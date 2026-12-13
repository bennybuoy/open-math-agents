import OMAReductions.R_Erdos826_erdos_826_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R1_H2_R2.H2 := by
  intro m hm
  let s := m.primeFactors.filter (fun p => ¬ p ^ 4 ≤ m)
  have hd : (∏ p ∈ s, p ^ m.factorization p) ∣ m := by
    have h := Finset.prod_dvd_prod_of_subset s m.primeFactors (Finset.filter_subset
      (fun p => ¬ p ^ 4 ≤ m) m.primeFactors) (f := fun p => p ^ m.factorization p)
    rw [← Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)] at h
    exact h
  have hs : (∑ p ∈ s, m.factorization p) ≤ 3 := by
    by_contra! h
    have hle : (m + 1) ^ 4 ≤ m ^ 4 := by
      calc
        _ ≤ (m + 1) ^ (∑ p ∈ s, m.factorization p) :=
          Nat.pow_le_pow_right (by omega) h
        _ = ∏ p ∈ s, (m + 1) ^ m.factorization p := (Finset.prod_pow_eq_pow_sum s _ _).symm
        _ ≤ ∏ p ∈ s, (p ^ m.factorization p) ^ 4 := by
          apply Finset.prod_le_prod'
          intro p hp
          rw [← pow_mul, mul_comm, pow_mul]
          exact Nat.pow_le_pow_left (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2) _
        _ ≤ m ^ 4 := by
          rw [Finset.prod_pow]
          exact Nat.pow_le_pow_left (Nat.le_of_dvd hm hd) _
    exact (Nat.not_succ_le_self m) ((Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hle)
  calc
    _ ≤ ∏ p ∈ s, 2 ^ m.factorization p := by
      apply Finset.prod_le_prod'
      intro p _
      exact Nat.lt_two_pow_self
    _ = 2 ^ (∑ p ∈ s, m.factorization p) := Finset.prod_pow_eq_pow_sum s _ _
    _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hs
    _ = 8 := by decide
