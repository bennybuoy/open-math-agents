import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1.H2 := by
  intro k N hk hN S hS ⟨a, d, hd, hdM, hmem⟩
  let x := fun t : ℕ => (a + t * d) % (4 * N)
  have bound (t : ℕ) (ht : t < k) : x t ≤ N :=
    (Finset.mem_Icc.mp (hS (hmem t ht))).2
  have step (t : ℕ) : x (t + 1) = (x t + d) % (4 * N) := by
    simp only [x, Nat.succ_mul, Nat.add_assoc, Nat.mod_add_mod]
  by_cases small : d ≤ 2 * N
  · have forward (t : ℕ) (ht : t < k) : x t = x 0 + t * d := by
      induction t with
      | zero => simp
      | succ t ih =>
        have bt := bound t (by omega)
        rw [step, Nat.mod_eq_of_lt (by omega), ih (by omega), Nat.succ_mul]
        omega
    refine ⟨x 0, d, hd, ?_⟩
    intro t ht
    rw [← forward t ht]
    exact hmem t ht
  · let e := 4 * N - d
    have back (i : ℕ) (hi : i + 1 < k) : x i = x (i + 1) + e := by
      have bi := bound i (by omega)
      have bj := bound (i + 1) hi
      have hs := step i
      by_cases wrap : x i + d < 4 * N
      · rw [Nat.mod_eq_of_lt wrap] at hs
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
        dsimp [e]
        omega
    have reverseOrder (t : ℕ) (ht : t < k) :
        x (k - 1 - t) = x (k - 1) + t * e := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hs := back (k - 1 - (t + 1)) (by omega)
        rw [show k - 1 - (t + 1) + 1 = k - 1 - t by omega, ih (by omega)] at hs
        rw [hs, Nat.succ_mul, Nat.add_assoc]
    refine ⟨x (k - 1), e, by dsimp [e]; omega, ?_⟩
    intro t ht
    rw [← reverseOrder t ht]
    exact hmem _ (by omega)
