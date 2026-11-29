import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2.H3 := by
  intro E m L _ hhit
  have count : ∀ k : ℕ, k * L ≤ m → k ≤ (E.filter fun i => i < k * L).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul] at hk ⊢
      obtain ⟨i, hi, hlo, hhi⟩ := hhit (k * L) hk
      have hsmall := ih (by omega)
      have hsub : (E.filter fun j => j < k * L) ⊂
          (E.filter fun j => j < k * L + L) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ?_
        · intro j hj
          obtain ⟨hjE, hjlt⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hjE, by omega⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hhi⟩, fun h => (Nat.not_lt_of_ge hlo) (Finset.mem_filter.mp h).2⟩
      have := Finset.card_lt_card hsub
      omega
  by_contra! h
  have := count (E.card + 1) h
  have bound := Finset.card_le_card (Finset.filter_subset (fun i => i < (E.card + 1) * L) E)
  omega
