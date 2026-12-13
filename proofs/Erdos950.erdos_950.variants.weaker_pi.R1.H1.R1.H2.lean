import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R1_H1_R1

open Finset Real

private lemma weighted (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ Nat.primesLE n, log p / p) ≤ log n + log 4 := by
  have hs : n.factorial.factorization.support ⊆ Nat.primesLE n := by
    intro p hp
    have h := Finsupp.mem_support_iff.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun e =>
      h (Nat.factorization_factorial_eq_zero_of_lt e),
      Classical.byContradiction fun e => h (Nat.factorization_eq_zero_of_not_prime _ e)⟩
  have hf := log_le_log (show (0 : ℝ) < n.factorial by positivity)
    (show (n.factorial : ℝ) ≤ (n : ℝ) ^ n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow, log_nat_eq_sum_factorization,
    Finsupp.sum_of_support_subset _ hs _ (by simp)] at hf
  have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Chebyshev.theta_eq_sum_primesLE_log, mul_comm] at ht
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [mul_sum, mul_add]
  refine le_trans ?_ (add_le_add hf ht)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := Nat.prime_of_mem_primesLE hp
  have hd : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial h (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have hu : (n : ℝ) / p ≤ (n.factorial.factorization p : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast h.pos : (0 : ℝ) < p), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n h.pos).le.trans
      (Nat.mul_le_mul_left p (Nat.succ_le_succ hd))
  convert mul_le_mul_of_nonneg_right hu (log_nonneg (by exact_mod_cast h.one_le : (1 : ℝ) ≤ p)) using 1 <;> ring

private lemma log_step (a b t : ℝ) (ha : 0 < a) (hab : a ≤ b) (ht : t ≤ a) :
    log a + t / a ≤ log b + t / b := by
  have hb := ha.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have e : t / a - t / b ≤ 1 - a / b := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hab)]
  linarith

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1_H1_R1.H2 := by
  let S (n : ℕ) := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p
  let T (n : ℕ) := ∑ p ∈ Nat.primesLE n, log p / p
  let B := S 2 - log (log 2) - (T 2 - log 4) / log 2
  refine ⟨B + 1, ?_⟩
  intro m hm
  have hi : S m ≤ B + log (log m) + (T m - log 4) / log m := by
    induction m, hm using Nat.le_induction with
    | base => unfold B; push_cast; linarith
    | succ n hn ih =>
      have ha := log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
      have hab := log_le_log (show (0 : ℝ) < n by positivity)
        (show (n : ℝ) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ n)
      have h := log_step _ _ (T n - log 4) ha hab (sub_le_iff_le_add.mpr (weighted n hn))
      have he : S (n+1) = S n + (T (n+1) - T n) / log (↑(n+1 : ℕ)) := by
        unfold S T
        rw [Nat.primesLE_succ]
        split
        · have hn' : n+1 ∉ Nat.primesLE n := by simp [Nat.mem_primesLE]
          rw [sum_insert hn', sum_insert hn', add_sub_cancel_right]
          have hl := ha.trans_le hab
          field_simp <;> ring
        · simp
      rw [he]
      simp only [sub_div] at h ih ⊢
      linarith
  have hp := log_pos (show (1 : ℝ) < m by exact_mod_cast (show 1 < m by omega))
  have hu : (T m - log 4) / log m ≤ 1 :=
    (div_le_one hp).mpr (sub_le_iff_le_add.mpr (weighted m hm))
  change S m ≤ _
  linarith
