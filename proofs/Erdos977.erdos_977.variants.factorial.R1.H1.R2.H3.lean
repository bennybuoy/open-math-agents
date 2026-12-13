import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R1_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_factorial_R1_H1_R2.H3 := by
  intro m hm
  let root (a : ℕ) := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / a)
  have hprod := Nat.prod_primeFactors_pow_factorization hm
  have divides (a : ℕ) : root a ^ a ∣ m := by
    refine dvd_trans ?_ (dvd_of_eq hprod.symm)
    unfold root
    rw [← prod_pow]
    apply prod_dvd_prod_of_dvd
    intro p _
    rw [← pow_mul]
    exact pow_dvd_pow p (Nat.div_mul_le_self _ _)
  refine ⟨root 2, root 3, divides 2, divides 3, hprod.le.trans ?_⟩
  unfold root
  rw [← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  rw [← pow_mul, ← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)
