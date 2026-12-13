import OMAReductions.R_Erdos897_erdos_897_variants_parts_i_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos897_erdos_897_variants_parts_i_R1_H1_R1.H2 := by
  intro g m E hE hzero hadd
  let a : ℝ := g m / m
  let r : ℕ → ℝ := fun i => g i - i * a
  have endpoint : r m = 0 := by
    by_cases hm : m = 0
    · simp [r, hm, hzero]
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    unfold r a
    field_simp
    <;> ring
  have err (i j : ℕ) (h : i + j ≤ m) :
      -E ≤ r (i+j) - (r i + r j) ∧ r (i+j) - (r i + r j) ≤ E := by
    rw [← abs_le]
    unfold r
    rw [Nat.cast_add, add_mul]
    rw [show g (i+j) - (i*a + j*a) - (g i - i*a + (g j - j*a)) =
      g (i+j) - (g i + g j) by ring]
    exact hadd i j h
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.range (m+1))
    (fun i => |r i|) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have pm : p ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  have bound (j : ℕ) (hj : j ≤ m) : -|r p| ≤ r j ∧ r j ≤ |r p| :=
    abs_le.mp (hmax j (Finset.mem_range.mpr (by omega)))
  refine ⟨a, fun i hi => (hmax i (Finset.mem_range.mpr (by omega))).trans ?_⟩
  by_cases h : p + p ≤ m
  · have e := err p p h
    have b := bound (p+p) h
    rcases le_total 0 (r p) with hs | hs
    · rw [abs_of_nonneg hs] at b ⊢
      linarith
    · rw [abs_of_nonpos hs] at b ⊢
      linarith
  · have e := err p (m-p) (by omega)
    rw [show p + (m-p) = m by omega, endpoint] at e
    have d := err (m-p) (p+p-m) (by omega)
    rw [show m-p + (p+p-m) = p by omega] at d
    have b := bound (p+p-m) (by omega)
    rcases le_total 0 (r p) with hs | hs
    · rw [abs_of_nonneg hs] at b ⊢
      linarith
    · rw [abs_of_nonpos hs] at b ⊢
      linarith
