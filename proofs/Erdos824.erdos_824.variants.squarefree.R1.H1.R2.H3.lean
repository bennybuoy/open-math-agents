import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R2

open Finset Filter

private lemma divisorMoment (k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ k ≤ C * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  let B := (N+1)^k
  refine ⟨B ^ (2^k), fun n hn => ?_⟩
  let S := n.primeFactors
  have localBound (p a : ℕ) (hp : 2 ≤ p) :
      (a+1)^k ≤ (if p < 2^k then B else 1) * p^a := by
    split
    · by_cases ha : N ≤ a+1
      · have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(a+1))).mp (hN (a+1) ha)
        rw [pow_succ] at h
        have h' : (a+1)^k ≤ 2^a := by
          exact_mod_cast (show ((↑(a+1 : ℕ) : ℝ)^k) ≤ 2^a by linarith)
        exact (h'.trans (Nat.pow_le_pow_left hp a)).trans
          (Nat.le_mul_of_pos_left _ (by unfold B; positivity))
      · exact (Nat.pow_le_pow_left (show a+1 ≤ N+1 by omega) k).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [one_mul]
      calc
        _ ≤ (2^a)^k := Nat.pow_le_pow_left a.lt_two_pow_self k
        _ = (2^k)^a := pow_right_comm _ _ _
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ S, (if p < 2^k then B else 1) * p ^ n.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      exact localBound p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = B ^ (S.filter (· < 2^k)).card * n := by
      rw [prod_mul_distrib, ← prod_filter, prod_const]
      exact congrArg (fun m : ℕ => B ^ (S.filter (· < 2^k)).card * m)
        (Nat.prod_primeFactors_pow_factorization hn).symm
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by unfold B; positivity)
      exact (card_le_card (show S.filter (· < 2^k) ⊆ range (2^k) from
        fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R2.H3 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have he := (div_lt_iff₀ hε).mp hk
  have hk0 : k ≠ 0 := by intro h; subst k; norm_num at he
  obtain ⟨C, hC⟩ := divisorMoment k
  refine ⟨max 1 (6 * (C:ℝ)), fun y hy n hn => ?_⟩
  obtain ⟨hy1, hyC⟩ := max_le_iff.mp hy
  have hy0 : 0 < y := by linarith
  by_cases h : n = 0
  · subst n
    simp only [Nat.divisors_zero, card_empty, Nat.cast_zero]
    positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk0).mp
  calc
    _ ≤ (C:ℝ) * n := by exact_mod_cast hC n h
    _ ≤ C * (6*y) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6 * C * y := by ring
    _ ≤ y * y := mul_le_mul_of_nonneg_right hyC hy0.le
    _ = y ^ (2:ℝ) := by rw [Real.rpow_two, sq]
    _ ≤ y ^ (ε * k) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    _ = _ := Real.rpow_mul_natCast hy0.le _ _
