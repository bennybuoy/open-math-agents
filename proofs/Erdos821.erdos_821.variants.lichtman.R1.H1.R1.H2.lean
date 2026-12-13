import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1

open Finset Filter

private theorem divisorBound (d : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ d ≤ C * n := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  let A := (K+1)^d
  refine ⟨A^(2^d), fun n hn => ?_⟩
  have localBound (p k : ℕ) (hp : 2 ≤ p) :
      (k+1)^d ≤ (if p < 2^d then A else 1) * p^k := by
    split
    · by_cases hk : k ≤ K
      · exact (Nat.pow_le_pow_left (Nat.succ_le_succ hk) d).trans
          (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
      have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(k+1))).mp (hK (k+1) (by omega))
      rw [pow_succ, show (1:ℝ)/2 * (2^k * 2) = 2^k by ring] at h
      have hh : (k+1)^d ≤ 2^k := by exact_mod_cast h.le
      exact hh.trans ((Nat.pow_le_pow_left hp k).trans
        (Nat.le_mul_of_pos_left _ (by unfold A; positivity)))
    · rename_i h
      rw [one_mul]
      calc
        _ ≤ (2^k)^d := Nat.pow_le_pow_left k.lt_two_pow_self d
        _ = (2^d)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  refine le_trans (Finset.prod_le_prod' (fun p hp =>
    localBound p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le)) ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const]
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [he]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by unfold A; positivity)
  apply le_trans _ (card_range (2^d)).le
  exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)

private theorem uniformBound (m : ℕ) (hm : 0 < m) :
    ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ x →
      (n.divisors.card : ℝ)^2 ≤ (x:ℝ)^((m:ℝ)⁻¹) := by
  obtain ⟨C,hC⟩ := divisorBound (2*m*2)
  filter_upwards [eventually_ge_atTop C] with x hx
  intro n hn hnx
  have h : (n.divisors.card^(2*m))^2 ≤ x^2 := by
    rw [← pow_mul, sq x]
    exact (hC n hn).trans (Nat.mul_le_mul hx hnx)
  have h' : n.divisors.card^(2*m) ≤ x := by nlinarith
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast, ← pow_mul]
  exact_mod_cast h'

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1.H2
  simpa only [one_div, Nat.cast_ofNat] using uniformBound 2000000 (by decide)
