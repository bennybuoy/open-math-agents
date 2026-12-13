import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R2

open Finset Filter

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R2.H1
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨fun A => ∑ i ∈ A, i, ?_⟩
  intro A B hA hB ne meet eq
  obtain ⟨x, hx⟩ := meet
  obtain ⟨ha, hb⟩ := mem_inter.mp hx
  obtain ⟨a, ea⟩ := card_eq_one.mp (show (A.erase x).card = 1 by
    rw [card_erase_of_mem ha, hA])
  obtain ⟨b, eb⟩ := card_eq_one.mp (show (B.erase x).card = 1 by
    rw [card_erase_of_mem hb, hB])
  change ∑ i ∈ A, i = ∑ i ∈ B, i at eq
  rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb, ea, eb,
    sum_singleton, sum_singleton] at eq
  have e : a = b := add_right_cancel eq
  apply ne
  rw [← insert_erase ha, ← insert_erase hb, ea, eb, e]
