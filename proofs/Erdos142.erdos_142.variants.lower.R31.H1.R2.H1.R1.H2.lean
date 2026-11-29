import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1.H2 := by
  classical
  intro A u m hu hmin hdrop
  let below (j : ℕ) := A.filter (fun a => a < 2 ^ j)
  let block (j : ℕ) := A ∩ Ico (2 ^ j) (2 ^ (j + 1))
  have bound (n : ℕ) :
      ∑ a ∈ below (m + n), (a : ℝ)⁻¹ ≤ u m - u (m + n) := by
    induction n with
    | zero =>
      have hempty : below m = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a
        change ¬ a ∈ A.filter _
        rw [mem_filter]
        exact fun ⟨ha, hlt⟩ => (hlt.not_ge (hmin a ha))
      simp [hempty]
    | succ n ih =>
      let j := m + n
      have hsplit : below (j + 1) = below j ∪ block j := by
        ext a
        simp only [below, block, mem_filter, mem_union, mem_inter, mem_Ico]
        have hp : 2 ^ j ≤ (2 : ℕ) ^ (j + 1) := by simp [pow_succ]
        by_cases ha : a ∈ A <;> simp [ha] <;> omega
      have hd : Disjoint (below j) (block j) := by
        simp only [Finset.disjoint_left, below, block, mem_filter, mem_inter, mem_Ico]
        exact fun a ha hb => ha.2.not_ge hb.2.1
      have hb : ∑ a ∈ block j, (a : ℝ)⁻¹ ≤ u j - u (j + 1) := by
        calc
          _ ≤ ∑ a ∈ block j, ((2 : ℝ) ^ j)⁻¹ := by
            apply sum_le_sum
            intro a ha
            apply inv_anti₀ (by positivity)
            exact_mod_cast (mem_Ico.mp (mem_inter.mp ha).2).1
          _ = ((block j).card : ℝ) / 2 ^ j := by simp [div_eq_mul_inv]
          _ ≤ _ := hdrop j (by dsimp [j]; omega)
      change ∑ a ∈ below (j + 1), (a : ℝ)⁻¹ ≤ u m - u (j + 1)
      rw [hsplit, sum_union hd]
      change ∑ a ∈ below j, (a : ℝ)⁻¹ ≤ u m - u j at ih
      linarith
  let n := A.sup id + 1
  have hall : below (m + n) = A := by
    apply filter_true_of_mem
    intro a ha
    have h : a ≤ A.sup id := Finset.le_sup (f := id) ha
    have hp : m + n < 2 ^ (m + n) := Nat.lt_two_pow_self
    dsimp [n] at *
    omega
  have h := bound n
  rw [hall] at h
  linarith [hu (m + n)]
