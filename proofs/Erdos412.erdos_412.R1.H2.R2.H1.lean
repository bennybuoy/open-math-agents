import OMAReductions.R_Erdos412_erdos_412_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos412_erdos_412_R1_H2_R2.H1 := by
  intro n hn
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  omega
