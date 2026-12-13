import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H3_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H3_R1.H1 := by
  intro m L R E hne huniq
  let S := fun x a : Fin m => ∀ b ∈ R, E x b → b = a
  have swap (P : Fin m → Fin m → Prop) [∀ x, DecidablePred (P x)] :
      ∑ x ∈ L, (R.filter (P x)).card =
        ∑ a ∈ R, (L.filter (fun x => P x a)).card := by
    simp only [card_filter]
    exact sum_comm
  calc
    2 * L.card = ∑ _x ∈ L, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ L, ((R.filter (S x)).card + (R.filter (E x)).card) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a, ha, hxa⟩ := hne x hx
      have hmem : a ∈ R.filter (E x) := mem_filter.mpr ⟨ha, hxa⟩
      by_cases hs : S x a
      · exact Nat.add_le_add
          (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hs⟩⟩)
          (card_pos.mpr ⟨a, hmem⟩)
      · unfold S at hs
        push Not at hs
        obtain ⟨b, hb, hxb, hba⟩ := hs
        have htwo : 1 < (R.filter (E x)).card :=
          one_lt_card_iff.mpr ⟨b, a, mem_filter.mpr ⟨hb, hxb⟩, hmem, hba⟩
        omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      have bound : (∑ a ∈ R, (L.filter (fun x => S x a)).card) ≤ R.card := by
        exact (sum_le_sum huniq).trans (show (∑ _a ∈ R, (1 : ℕ)) ≤ R.card by simp)
      exact Nat.add_le_add ((swap S).le.trans bound) (swap E).le
