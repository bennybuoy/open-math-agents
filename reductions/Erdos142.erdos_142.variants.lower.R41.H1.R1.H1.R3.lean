import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R3

open Real Finset

/-- A fourth-power saving in the dyadic scale for the unweighted count. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ range (2 ^ (j + 1)) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ S) →
    (S.card : ℝ) ≤ A * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 4

/-- Summability of the numerical dyadic majorant. The logarithm in the
numerator is linear in j, so this follows from the p-series with p = 2. -/
def H2 : Prop :=
  Summable (fun j : ℕ =>
    ((2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 4) *
      (log ((2 : ℝ) ^ (j + 1)) ^ 2 / (2 : ℝ) ^ j))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1.H1 := by
  rintro ⟨A, hA, hcount⟩ hsum
  let f := fun j : ℕ => ((2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 4) *
      (log ((2 : ℝ) ^ (j + 1)) ^ 2 / (2 : ℝ) ^ j)
  change Summable f at hsum
  refine ⟨A * ∑' j, f j, ?_⟩
  intro T hfree
  let w := fun x : ℕ => log (x : ℝ) ^ 2 / x
  have bound (n : ℕ) :
      ∑ x ∈ T.filter (fun x => x < 2 ^ n), w x ≤ A * ∑ j ∈ range n, f j := by
    induction n with
    | zero =>
      simp only [pow_zero, range_zero, sum_empty, mul_zero]
      apply le_of_eq
      apply sum_eq_zero
      intro x hx
      have hx' := (mem_filter.mp hx).2
      simp [w, show x = 0 by omega]
    | succ j ih =>
      let U := T.filter (fun x => x < 2 ^ (j + 1))
      let S := U.filter (fun x => ¬ x < 2 ^ j)
      have hsub : S ⊆ range (2 ^ (j + 1)) := by
        intro x hx
        exact mem_range.mpr (mem_filter.mp (mem_filter.mp hx).1).2
      have hc := hcount j S hsub (by
        rintro ⟨a, d, hd, hp⟩
        exact hfree ⟨a, d, hd, fun i hi => (mem_filter.mp (mem_filter.mp (hp i hi)).1).1⟩)
      have hsmall : U.filter (fun x => x < 2 ^ j) = T.filter (fun x => x < 2 ^ j) := by
        ext x
        simp only [U, mem_filter, pow_succ]
        have : 0 < 2 ^ j := by positivity
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have hb : ∑ x ∈ S, w x ≤ A * f j := by
        let b := log ((2 : ℝ) ^ (j + 1)) ^ 2 / (2 : ℝ) ^ j
        calc
          _ ≤ ∑ _x ∈ S, b := by
            apply sum_le_sum
            intro x hx
            have hlo : (2 : ℝ) ^ j ≤ x := by
              exact_mod_cast le_of_not_gt (mem_filter.mp hx).2
            have hhi : (x : ℝ) ≤ 2 ^ (j + 1) := by
              exact_mod_cast (mem_range.mp (hsub hx)).le
            have hx1 : 1 ≤ (x : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hlo
            exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (log_nonneg hx1)
              (log_le_log (by linarith) hhi) 2) (by positivity) hlo
          _ = (S.card : ℝ) * b := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by
            unfold f
            rw [← mul_assoc, ← mul_div_assoc A]
            exact mul_le_mul_of_nonneg_right hc (show 0 ≤ b by unfold b; positivity)
      rw [sum_range_succ, mul_add, ← sum_filter_add_sum_filter_not U (fun x => x < 2 ^ j),
        hsmall]
      exact add_le_add ih hb
  let n := T.sup id + 1
  have hall : T.filter (fun x => x < 2 ^ n) = T := by
    apply filter_true_of_mem
    intro x hx
    have hx' : x ≤ T.sup id := le_sup (f := id) hx
    exact lt_trans (Nat.lt_succ_of_le hx') (Nat.lt_two_pow_self)
  have hn := bound n
  rw [hall] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (range n) (fun j _ => by unfold f; positivity)) hA)

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R3
