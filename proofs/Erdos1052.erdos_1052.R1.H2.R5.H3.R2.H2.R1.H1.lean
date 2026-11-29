import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H1 := by
  intro S e
  have bound (T : Finset ℕ) : ∀ k : ℕ, 2 ≤ k →
      (∀ p ∈ T, k ≤ p ∧ 2 ≤ e p) →
      (∏ p ∈ T, (1 + 1 / (p : ℚ) ^ e p)) ≤ (k : ℚ) / (k - 1 : ℚ) := by
    induction T using Finset.strongInduction with
    | H T ih =>
      intro k hk hT
      have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
      by_cases h : T.Nonempty
      · let m := T.min' h
        have hm : m ∈ T := T.min'_mem h
        obtain ⟨hkm, he⟩ := hT m hm
        have hmq : (k : ℚ) ≤ m := by exact_mod_cast hkm
        have hmpos : (0 : ℚ) < m := by linarith
        have tail := ih (T.erase m) (Finset.erase_ssubset hm) (m + 1) (by omega)
          (by
            intro p hp
            obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
            have hle : m ≤ p := T.min'_le p hp
            exact ⟨by omega, (hT p hp).2⟩)
        push_cast at tail
        rw [add_sub_cancel_right] at tail
        have hpow := pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ m) he
        have hf := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (m : ℚ)^2) hpow
        rw [← Finset.mul_prod_erase _ _ hm]
        calc
          _ ≤ (1 + 1 / (m : ℚ)^2) * (((m : ℚ) + 1) / m) :=
            mul_le_mul (add_le_add (le_refl (1 : ℚ)) hf) tail (by positivity) (by positivity)
          _ ≤ (m : ℚ) / (m - 1 : ℚ) := by
            field_simp [show (0 : ℚ) < m - 1 by linarith, hmpos]
            nlinarith
          _ ≤ (k : ℚ) / (k - 1 : ℚ) := by
            apply (div_le_div_iff₀ (by linarith) (by linarith)).2
            nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.prod_empty]
        apply (le_div_iff₀ (by linarith)).2
        linarith
  intro hS
  convert bound S 5 (by decide) hS using 1 <;> norm_num
