import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R3

/-! Bound the tail by comparing powers of T with the prime factorization of T factorial. -/
open Finset
open scoped Classical

private lemma decay (a r : ℕ) (hr : 10 + 4 * a ≤ r) :
    (r + 2) * (a + 1) * 2 * 2 ^ r ≤ 3 ^ r := by
  induction a generalizing r with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hr
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      rw [pow_succ, pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right 3 ih)
      rw [← mul_assoc, mul_right_comm _ (2 ^ r), mul_right_comm _ (2 ^ r) 3]
      apply Nat.mul_le_mul_right
      omega
  | succ a ih =>
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
    have h := ih s (by omega)
    rw [pow_add, pow_add]
    calc
      _ ≤ (s + 2) * (a + 1) * 2 * 2 ^ s * 3 ^ 4 := by
        rw [← mul_assoc, mul_right_comm _ (2 ^ s), mul_right_comm _ (2 ^ s) (3 ^ 4)]
        apply Nat.mul_le_mul_right
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ h

private lemma charge (a p r T : ℕ) (hp : p.Prime) (hr : 10 + 4 * a ≤ r)
    (hl : p ^ (r + 1) ≤ T) :
    (r + 2) * (a * ((T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r)) ≤ T / p := by
  have hd : 3 * ((p + 1) / 2) ≤ 2 * p := by have := hp.two_le; omega
  have h : (r + 2) * a * 2 * ((p + 1) / 2) ^ r ≤ p ^ r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 ^ r by positivity)
    calc
      _ = (r + 2) * a * 2 * (3 * ((p + 1) / 2)) ^ r := by rw [mul_pow]; ring
      _ ≤ (r + 2) * (a + 1) * 2 * (2 * p) ^ r := by gcongr; omega
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc, mul_comm (p ^ r)]
        exact Nat.mul_le_mul_right _ (decay a r hr)
  have hq := Nat.div_pos hl (pow_pos hp.pos (r + 1))
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  calc
    _ ≤ (r + 2) * (a * ((2 * (T / p ^ (r + 1))) * ((p + 1) / 2) ^ r)) * p := by
      gcongr
      omega
    _ = T / p ^ (r + 1) * ((r + 2) * a * 2 * ((p + 1) / 2) ^ r * p) := by ring
    _ ≤ T / p ^ (r + 1) * (p ^ r * p) := by gcongr
    _ ≤ T := by rw [← pow_succ]; exact Nat.div_mul_le_self _ _


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R3.H1 := by
  intro A
  refine ⟨11 + 4 * A, by omega, 2, ?_⟩
  intro T hT
  let R := fun p => Nat.log p T - 1
  let P := (range (T + 1)).filter (fun p => Nat.Prime p ∧ p ^ (11 + 4 * A) ≤ T)
  refine ⟨R, ?_⟩
  apply (Nat.pow_le_pow_iff_right (show 1 < T by omega)).mp
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  apply le_trans _ (Nat.factorial_le_pow T)
  calc
    _ ≤ ∏ p ∈ P, p ^ T.factorial.factorization p := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨prime, small⟩ := (mem_filter.mp hp).2
      have hs := Nat.le_log_of_pow_le prime.one_lt small
      have he : R p + 1 = Nat.log p T := by unfold R; omega
      have hl : p ^ (R p + 1) ≤ T := by
        rw [he]
        exact Nat.pow_log_le_self p (by omega)
      have hu : T ≤ p ^ (R p + 2) := by
        rw [show R p + 2 = (Nat.log p T).succ by omega]
        exact (Nat.lt_pow_succ_log_self prime.one_lt T).le
      apply le_trans (Nat.pow_le_pow_left hu _)
      rw [← pow_mul]
      apply Nat.pow_le_pow_right prime.pos
      apply le_trans (charge A p (R p) T prime (by omega) hl)
      rw [Nat.factorization_factorial prime (Nat.lt_succ_self _)]
      simpa using single_le_sum (f := fun i => T / p ^ i) (s := Ico 1 (Nat.log p T + 1))
        (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p T + 1) by
          rw [mem_Ico]; omega)
    _ ≤ T.factorial := by
      apply Nat.le_of_dvd (Nat.factorial_pos _)
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero T)]
      apply prod_dvd_prod_of_subset
      intro p hp
      obtain ⟨ht, prime, _⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨prime, prime.dvd_factorial.mpr
        (Nat.le_of_lt_succ (mem_range.mp ht)), Nat.factorial_ne_zero _⟩
