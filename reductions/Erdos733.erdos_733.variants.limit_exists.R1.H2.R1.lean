import OMAReductions.R_Erdos733_erdos_733_variants_limit_exists_R1

/-!
A count at scale m+n may exceed the product at scales m and n by
exp(C √m) when m ≤ n. Adding 2C √n to the logarithm absorbs this
loss and permits an application of Fekete's lemma.
-/

open Erdos733 Filter Topology

namespace OMA.R_Erdos733_erdos_733_variants_limit_exists_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ ((allLinesSequences (n * n)).ncard : ℝ)

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, m ≤ n →
    ((allLinesSequences ((m + n) * (m + n))).ncard : ℝ) ≤ ((allLinesSequences (m * m)).ncard : ℝ) * ((allLinesSequences (n * n)).ncard : ℝ) * Real.exp (C * Real.sqrt m)

section Proof

private theorem sqrt_gap (m n : ℕ) (h : m ≤ n) :
    2 * Real.sqrt ((m : ℝ) + n) ≤ Real.sqrt m + 2 * Real.sqrt n := by
  have hm : (m : ℝ) ≤ n := by exact_mod_cast h
  have hs := Real.sqrt_le_sqrt hm
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    Real.sq_sqrt (show 0 ≤ (m : ℝ) + n by positivity),
    mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (m : ℝ)),
    Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (n : ℝ)]

theorem main : H1 → H2 → OMA.R_Erdos733_erdos_733_variants_limit_exists_R1.H2 := by
  rintro h ⟨C, hC, hb⟩
  let count := fun n : ℕ => ((allLinesSequences (n * n)).ncard : ℝ)
  change ∀ m n : ℕ, m ≤ n → count (m + n) ≤ count m * count n * Real.exp (C * Real.sqrt m) at hb
  have hp (n : ℕ) : 0 < count n := lt_of_lt_of_le zero_lt_one (h n)
  let u := fun n : ℕ => Real.log (count n) + 2 * C * Real.sqrt n
  have ordered (m n : ℕ) (hmn : m ≤ n) : u (m + n) ≤ u m + u n := by
    have hl := Real.log_le_log (hp _) (hb m n hmn)
    rw [Real.log_mul (mul_pos (hp m) (hp n)).ne' (Real.exp_pos _).ne',
      Real.log_mul (hp m).ne' (hp n).ne', Real.log_exp] at hl
    dsimp [u]
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left (sqrt_gap m n hmn) hC]
  have hu : Subadditive u := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact ordered m n hmn
    · rw [Nat.add_comm, add_comm (u m)]
      exact ordered n m hnm
  have hbd : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (add_nonneg (Real.log_nonneg (h n)) (by positivity)) (by positivity)
  have he : Tendsto (fun n : ℕ => 2 * C * Real.sqrt n / n) atTop (𝓝 (0 : ℝ)) := by
    have hi : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_div_assoc, Real.sqrt_div_self, mul_zero] using
      (tendsto_const_nhds (x := 2 * C)).mul hi
  refine ⟨hu.lim, ?_⟩
  simpa only [u, add_div, add_sub_cancel_right, sub_zero, count] using
    (hu.tendsto_lim hbd).sub he

end Proof

end OMA.R_Erdos733_erdos_733_variants_limit_exists_R1_H2_R1
