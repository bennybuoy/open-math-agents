import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R2.H2 := by
  intro w u hw hu hb
  have hu₀ (j : ℕ) : 0 ≤ u j :=
    (sum_nonneg fun x _ => hw x).trans (hb j)
  have bound (j : ℕ) :
      ∑ x ∈ range (4^j + 1), w x ≤ (∑ x ∈ range 2, w x) + ∑ i ∈ range j, u i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : 4^j + 1 ≤ 4^(j+1) + 1 := by rw [pow_succ]; omega
      have e : Ico (4^j + 1) (4^(j+1) + 1 : ℕ) = Ioc (4^j) (4^(j+1)) := by
        ext x
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [← sum_range_add_sum_Ico w h, e, sum_range_succ u, ← add_assoc]
      exact add_le_add ih (hb j)
  refine summable_of_sum_range_le (c := (∑ x ∈ range 2, w x) + ∑' j, u j) hw fun n => ?_
  have hn : n ≤ 4^n + 1 := (Nat.lt_pow_self (by decide : 1 < 4) (n := n)).le.trans
    (Nat.le_succ _)
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun x _ _ => hw x)).trans
    ((bound n).trans (add_le_add_right (hu.sum_le_tsum _ (fun i _ => hu₀ i)) _))
