import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  have hbal := congrArg (fun k : ℕ => k.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R2_H1_R5.balance_eq hn)
  rw [Nat.factorization_prod (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne'] at hbal
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hbal
  have hcount : (n.primeFactors.erase 2).card ≤ 1 + n.factorization 2 := by
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        have hodd : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
        apply Nat.prime_two.factorization_pos_of_dvd (by positivity)
        have := Nat.odd_iff.mp hodd
        omega
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
      _ = _ := hbal
  by_cases h : 2 ∈ n.primeFactors
  · have := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h] at hcount
    omega
