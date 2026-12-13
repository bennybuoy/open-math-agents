import OMAReductions.R_Erdos826_erdos_826_R1

namespace OMA.R_Erdos826_erdos_826_R1_H2_R2

-- Fixed-exponent divisor bound for the tail.
def H1 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, 1 ≤ m →
    (∏ p ∈ m.primeFactors, (m.factorization p + 1)) ^ 10 ≤ A * m

-- At most three prime factors counted with multiplicity exceed m^(1/4).
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ 4 ≤ m),
      (m.factorization p + 1)) ≤ 8

-- Only the small-prime contribution on the first floor(n^(1/10)) shifts.
def H3 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ^ 10 ≤ n →
    (∏ p ∈ (n + k).primeFactors.filter (fun p => p ^ 4 ≤ n + k),
      ((n + k).factorization p + 1)) ≤ B * k

theorem main : H1 → H2 → H3 → OMA.R_Erdos826_erdos_826_R1.H2 := by
  rintro ⟨A, hA⟩ hlarge ⟨B, hB⟩
  let C := 2 * A + 8 * B + 1
  refine ⟨C, by unfold C; omega, ?_⟩
  intro N
  obtain ⟨n, hn, hshort⟩ := hB N
  refine ⟨n, hn, ?_⟩
  intro k hk
  have hm : 1 ≤ n + k := by omega
  by_cases h : k ^ 10 ≤ n
  · rw [← Finset.prod_filter_mul_prod_filter_not (n + k).primeFactors
      (fun p => p ^ 4 ≤ n + k)]
    calc
      _ ≤ B * k * 8 := Nat.mul_le_mul (hshort k hk h) (hlarge (n + k) hm)
      _ = 8 * B * k := by ring
      _ ≤ C * k := Nat.mul_le_mul_right k (by unfold C; omega)
  · have hk' : k ≤ k ^ 10 := Nat.le_self_pow (by decide) k
    have hc : 2 * A ≤ C ^ 10 := le_trans (show 2 * A ≤ C by unfold C; omega)
      (Nat.le_self_pow (by decide) C)
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    calc
      _ ≤ A * (n + k) := hA (n + k) hm
      _ ≤ A * (2 * k ^ 10) := Nat.mul_le_mul_left A (by omega)
      _ = 2 * A * k ^ 10 := by ring
      _ ≤ C ^ 10 * k ^ 10 := Nat.mul_le_mul_right _ hc
      _ = (C * k) ^ 10 := (mul_pow C k 10).symm

end OMA.R_Erdos826_erdos_826_R1_H2_R2
