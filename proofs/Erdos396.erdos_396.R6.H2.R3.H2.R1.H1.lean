import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1.H1 := by
  classical
  intro n B hn hB
  have factors : (range (B+1)).filter (fun p => p.Prime ∧ p ∣ n) = n.primeFactors := by
    ext p
    simp only [mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hp, hd⟩
      exact ⟨hp, hd, hn.ne'⟩
    · rintro ⟨hp, hd, _⟩
      have := Nat.le_of_dvd hn hd
      exact ⟨by omega, hp, hd⟩
  rw [factors]
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [← Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      apply Finset.prod_le_prod'
      intro p hp
      exact Nat.pow_log_le_self 2 (Nat.mem_primeFactors.mp hp).1.ne_zero
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ B := hB
