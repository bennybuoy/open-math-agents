import OMAReductions.R_Erdos826_erdos_826_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R1_H2_R2.H1 := by
  refine ⟨(10 ^ 10) ^ (2 ^ 10), ?_⟩
  intro m hm
  let c : ℕ → ℕ := fun p => if p < 2 ^ 10 then 10 ^ 10 else 1
  have local_bound (p e : ℕ) (hp : 2 ≤ p) : (e + 1) ^ 10 ≤ c p * p ^ e := by
    unfold c
    split
    · -- Group the exponent into blocks of ten.
      have he : e + 1 ≤ 10 * 2 ^ (e / 10) := by
        have : e / 10 < 2 ^ (e / 10) := Nat.lt_two_pow_self
        omega
      calc
        _ ≤ (10 * 2 ^ (e / 10)) ^ 10 := Nat.pow_le_pow_left he _
        _ = 10 ^ 10 * 2 ^ (e / 10 * 10) := by rw [mul_pow, pow_mul]
        _ ≤ 10 ^ 10 * p ^ e := Nat.mul_le_mul_left _ (le_trans
          (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_right (by omega) (by omega)))
    · rename_i h
      rw [one_mul]
      calc
        _ ≤ (2 ^ e) ^ 10 := Nat.pow_le_pow_left (show e < 2 ^ e from Nat.lt_two_pow_self) _
        _ = (2 ^ 10) ^ e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ p ^ e := Nat.pow_le_pow_left (le_of_not_gt h) _
  have hc : (∏ p ∈ m.primeFactors, c p) ≤ (10 ^ 10) ^ (2 ^ 10) := by
    unfold c
    rw [← Finset.prod_filter, Finset.prod_const]
    apply Nat.pow_le_pow_right (by decide)
    exact (Finset.card_le_card (show _ ⊆ Finset.range (2 ^ 10) from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (Finset.card_range _).le
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, c p * p ^ m.factorization p :=
      Finset.prod_le_prod' (fun p hp => local_bound p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      exact Nat.mul_le_mul hc (Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)).le
