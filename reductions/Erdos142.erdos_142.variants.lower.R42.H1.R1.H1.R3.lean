import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R3

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42


/-- Above the inverse square threshold, one can double the density while
retaining at least three quarters of the logarithmic scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, A < ((n : ℝ) + 1)^2 * ((r k (4 ^ n) : ℝ) / 4 ^ n) →
      ∃ m : ℕ, m < n ∧ 3 * n ≤ 4 * m ∧ 2 * ((r k (4 ^ n) : ℝ) / 4 ^ n) ≤ ((r k (4 ^ m) : ℝ) / 4 ^ m)

/-- The shifted inverse square series converges. -/
def H2 : Prop := Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1.H1 := by
  intro inc series k hk ho
  let density (l n : ℕ) : ℝ := (r l (4 ^ n) : ℝ) / 4 ^ n
  obtain ⟨A, hA, step⟩ := inc k hk ho
  have bound (n : ℕ) : ((n : ℝ) + 1)^2 * density k n ≤ A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra! h
      obtain ⟨m, hm, hs, hd⟩ := step n h
      have hs' : 3 * (n : ℝ) ≤ 4 * m := by exact_mod_cast hs
      have sq : ((n : ℝ) + 1)^2 ≤ 2 * ((m : ℝ) + 1)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℝ) + 4 - 3 * (n + 1) by linarith)
          (show 0 ≤ 4 * (m : ℝ) + 4 + 3 * (n + 1) by positivity),
          sq_nonneg ((m : ℝ) + 1)]
      apply h.not_ge
      calc
        _ ≤ 2 * ((m : ℝ) + 1)^2 * density k n :=
          mul_le_mul_of_nonneg_right sq (by unfold density; positivity)
        _ = ((m : ℝ) + 1)^2 * (2 * density k n) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans (ih m hm)
  let b (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^2
  refine ⟨4 * A * ∑' j, b j, ?_⟩
  intro S hf
  let T (n : ℕ) := S.filter (fun x => x < 4^n)
  have partialSum (n : ℕ) :
      ∑ x ∈ T n, (x : ℝ)⁻¹ ≤ 4 * A * ∑ j ∈ Finset.range n, b j := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      apply Finset.sum_nonpos
      intro x hx
      have hx' : x < 4^0 := (Finset.mem_filter.mp hx).2
      simp [show x = 0 by norm_num at hx'; omega]
    | succ n ih =>
      let U := T (n+1) \ T n
      have sub : T n ⊆ T (n+1) := by
        intro x hx
        obtain ⟨hxs, hlt⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxs, lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have limits (x : ℕ) (hx : x ∈ U) : 4^n ≤ x ∧ x < 4^(n+1) := by
        simp only [U, T, Finset.mem_sdiff, Finset.mem_filter] at hx
        exact ⟨le_of_not_gt fun h => hx.2 ⟨hx.1.1, h⟩, hx.1.2⟩
      have hu : U ⊆ S := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      have card : U.card ≤ r k (4^(n+1)) := by
        apply card_le_r
        · intro x hx
          exact Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow n 4 (by decide))
            (limits x hx).1, (limits x hx).2.le⟩
        · exact fun V hv hp => hf V (hv.trans (show (U : Set ℕ) ⊆ S from hu)) hp
      have localBound : ∑ x ∈ U, (x : ℝ)⁻¹ ≤ 4 * A * b n := by
        calc
          _ ≤ ∑ _x ∈ U, ((4 : ℝ)^n)⁻¹ := by
            apply Finset.sum_le_sum
            intro x hx
            exact inv_anti₀ (by positivity) (by exact_mod_cast (limits x hx).1)
          _ = (U.card : ℝ) / 4^n := by simp [div_eq_mul_inv]
          _ ≤ (r k (4^(n+1)) : ℝ) / 4^n :=
            div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)
          _ = 4 * density k (n+1) := by unfold density; rw [pow_succ]; ring
          _ ≤ 4 * A * b n := by
            have mono := mul_le_mul_of_nonneg_right
              (show ((n : ℝ)+1)^2 ≤ (((n+1 : ℕ) : ℝ)+1)^2 by push_cast; gcongr <;> linarith)
              (show 0 ≤ density k (n+1) by unfold density; positivity)
            unfold b
            rw [← mul_div_assoc (4 * A), mul_one]
            apply (le_div_iff₀ (by positivity)).mpr
            nlinarith [mono.trans (bound (n+1))]
      rw [Finset.sum_range_succ, mul_add, ← Finset.sum_sdiff sub]
      exact (add_le_add localBound ih).trans_eq (add_comm _ _)
  let N := S.sup id + 1
  have eq : T N = S := by
    apply Finset.filter_true_of_mem
    intro x hx
    have le : x ≤ S.sup id := Finset.le_sup (f := id) hx
    exact lt_trans (show x < N by unfold N; omega) (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide) N))
  rw [← eq]
  exact (partialSum N).trans (mul_le_mul_of_nonneg_left
    (Summable.sum_le_tsum (Finset.range N) (fun j _ => by unfold b; positivity)
      (show Summable b from series)) (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R3
