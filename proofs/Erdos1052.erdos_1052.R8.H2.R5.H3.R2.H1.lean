import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R5_H3_R2

open Finset

private lemma odd_tail (T : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (ht : ∀ q ∈ T, k + 2 ≤ q ∧ q % 2 = 1) :
    ∑ q ∈ T, 1 / (q : ℝ)^2 ≤ 1 / (2 * (k : ℝ)) := by
  induction T using Finset.induction_on_min generalizing k with
  | empty => rw [sum_empty]; positivity
  | insert q T hmin ih =>
    obtain ⟨hq, ho⟩ := ht q (mem_insert_self _ _)
    have hq0 : 0 < q := by omega
    have tail := ih q hq0 (by
      intro r hr
      have hr' := (ht r (mem_insert_of_mem hr)).2
      have := hmin r hr
      exact ⟨by omega, hr'⟩)
    rw [sum_insert (fun h => (lt_irrefl q) (hmin q h))]
    refine (add_le_add_right tail _).trans ?_
    have hl : (k : ℝ) + 2 ≤ q := by exact_mod_cast hq
    have hk' : (0 : ℝ) < k := by positivity
    have hq' : (0 : ℝ) < q := by positivity
    field_simp
    nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R5_H3_R2.H1 := by
  intro S R e _ hr he
  have powBound (q : ℕ) (a : 0 < q) (b : ℕ) (hb : b ≤ e q) :
      1 / (q : ℝ) ^ e q ≤ 1 / (q : ℝ) ^ b := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ q from a) hb
  have tail : ∑ q ∈ R.erase 2, 1 / (q : ℝ) ^ e q ≤ 1 / (2 * (3 : ℝ)) := by
    have good (q : ℕ) (h : q ∈ R.erase 2) : q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q := by
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      exact (hr q hm).resolve_left (fun h => hne h.1)
    refine le_trans (sum_le_sum (fun q h => powBound q (good q h).1.pos 2
      (good q h).2.2)) (odd_tail _ 3 (by decide) ?_)
    intro q h
    exact ⟨(good q h).2.1, (good q h).1.eq_two_or_odd.resolve_left (mem_erase.mp h).1⟩
  have bound : ∑ q ∈ R, 1 / (q : ℝ) ^ e q ≤ 18 / 100 := by
    by_cases h : 2 ∈ R
    · have hh : 16 ≤ e 2 := ((hr 2 h).resolve_right (fun h => by omega)).2
      rw [← add_sum_erase _ _ h]
      have := powBound 2 (by decide) 16 hh
      refine (add_le_add this tail).trans ?_
      norm_num
    · rw [erase_eq_of_notMem h] at tail
      linarith
  have he' : (∏ p ∈ S, (1 + 1 / (p : ℝ))) *
      (∏ q ∈ R, (1 + 1 / (q : ℝ) ^ e q)) = 2 := by
    have hc := congrArg (fun x : ℚ => (x : ℝ)) he
    push_cast at hc
    exact hc
  have hlog : Real.log 2 ≤ (∑ p ∈ S, 1 / (p : ℝ)) +
      ∑ q ∈ R, 1 / (q : ℝ) ^ e q := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    rw [Real.exp_add, ← he']
    exact mul_le_mul (Real.prod_one_add_le_exp_sum S
      (f := fun p => 1 / (p : ℝ)) (fun _ => by positivity))
      (Real.prod_one_add_le_exp_sum R (f := fun q => 1 / (q : ℝ) ^ e q)
        (fun _ => by positivity)) (by positivity) (by positivity)
  have result : (1 : ℝ) / 2 ≤ ∑ p ∈ S, 1 / (p : ℝ) := by
    linarith [Real.log_two_gt_d9]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact result
