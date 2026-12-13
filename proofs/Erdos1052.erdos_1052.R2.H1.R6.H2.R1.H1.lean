import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R6_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R6_H2_R1.H1 := by
  intro k
  let T (n : ℕ) : Set (Fin n → ℕ) :=
    {x | (∀ i, 0 < x i) ∧ ∏ i, (1 + x i) = 2 * ∏ i, x i}
  have finite (n : ℕ) : (T n).Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hne hle
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    -- Cross multiplication makes every factor weakly larger and one strictly larger.
    have h : ∏ j, (1 + y j) * x j < ∏ j, (1 + x j) * y j := by
      apply prod_lt_prod
      · exact fun j _ => Nat.mul_pos (by omega) (hx.1 j)
      · intro j _
        rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y j)]
        exact Nat.add_le_add_right (hle j) _
      · refine ⟨i, mem_univ _, ?_⟩
        rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y i)]
        exact Nat.add_lt_add_right (lt_of_le_of_ne (hle i) hi) _
    rw [prod_mul_distrib, prod_mul_distrib, hy.2, hx.2, mul_right_comm] at h
    exact lt_irrefl _ h
  have bounds (n : ℕ) : ∃ b : ℕ, ∀ x ∈ T n, (∏ i, x i) ≤ b := by
    obtain ⟨b, hb⟩ := ((finite n).image (fun x => ∏ i, x i)).bddAbove
    exact ⟨b, fun x hx => hb ⟨x, hx, rfl⟩⟩
  choose b hb using bounds
  refine ⟨(range (k + 1)).sup b, ?_⟩
  intro S f hk hp he
  let e := (S.orderIsoOfFin rfl).toEquiv
  have reindex (g : ℕ → ℕ) : (∏ i, g (e i)) = ∏ j ∈ S, g j :=
    (Equiv.prod_comp e (fun j : S => g j)).trans (prod_finset_coe g S)
  rw [← reindex f]
  refine le_trans (hb S.card (fun i => f (e i)) ⟨fun i => hp _ (e i).property, ?_⟩)
    (le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [reindex f, ← he]
  exact reindex (fun j => 1 + f j)
