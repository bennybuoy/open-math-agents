import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R2.H1 := by
  intro r A hA hd k hk S T hS hT hSc hTc heq
  have room : r - k ≤ (A \ (S ∪ T)).card := by
    have := card_union_le S T
    have bound : A.card ≤ (A \ (S ∪ T)).card + (S ∪ T).card :=
      card_le_card_sdiff_add_card
    omega
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq room
  have sub : U ⊆ A := hU.trans sdiff_subset
  have ds : Disjoint S U := disjoint_left.mpr fun _ hs hu =>
    (mem_sdiff.mp (hU hu)).2 (mem_union_left _ hs)
  have dt : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_sdiff.mp (hU hu)).2 (mem_union_right _ ht)
  have padded : S ∪ U = T ∪ U := by
    apply hd (union_subset hS sub) (union_subset hT sub)
    · rw [card_union_of_disjoint ds]
      omega
    · rw [card_union_of_disjoint dt]
      omega
    · rw [prod_union ds, prod_union dt, heq]
  rw [← union_sdiff_cancel_right ds, padded, union_sdiff_cancel_right dt]
