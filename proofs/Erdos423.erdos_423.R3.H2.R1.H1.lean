import OMAReductions.R_Erdos423_erdos_423_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R3_H2_R1.H1 := by
  intro a ha i j hi hij
  let s := ∑ l ∈ Icc i j, a l
  by_contra h
  have avoid (n : ℕ) : a (n + 1) ≠ s := fun e => h ⟨n, e⟩
  -- If the sum is omitted, the greedy rule keeps every later term below it.
  have bounds (n : ℕ) : n ≤ a (j + n) ∧ a (j + n) < s := by
    induction n with
    | zero =>
      rw [Nat.add_zero]
      have le : a j ≤ s :=
        single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hij.le, le_rfl⟩)
      have ne : a j ≠ s := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using avoid (j - 1)
      exact ⟨Nat.zero_le _, lt_of_le_of_ne le ne⟩
    | succ n ih =>
      rw [← Nat.add_assoc]
      obtain ⟨_, grow, greedy⟩ := ha.2.2 (j + n + 1) (by omega)
      rw [Nat.add_sub_cancel] at grow greedy
      have le : a (j + n + 1) ≤ s := by
        by_contra! hs
        exact greedy s ih.2 hs ⟨i, j, hi, hij, by omega, rfl⟩
      exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt ih.1 grow), lt_of_le_of_ne le (avoid _)⟩
  exact (not_lt_of_ge (bounds s).1) (bounds s).2
