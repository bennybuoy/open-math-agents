import OMAReductions.R_Erdos890_erdos_890_parts_a_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R1_H1_R1.H2 := by
  intro X
  let pairs := (Icc 1 (Nat.sqrt X)) ×ˢ (Icc 1 (Nat.log 2 X))
  refine le_trans (b := (pairs.image fun a => a.1 ^ a.2).card) (card_le_card ?_) ?_
  · intro n hn
    obtain ⟨hr, hpow, hnp⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hX : p ^ k ≤ X := Nat.le_of_lt_succ (mem_range.mp hr)
    have hk1 : k ≠ 1 := by
      intro he
      exact hnp (by simpa [he] using hp)
    have hbase : p ≤ Nat.sqrt X :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)).trans hX)
    have hexp : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hX)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, hbase⟩, mem_Icc.mpr ⟨hk, hexp⟩⟩, rfl⟩
  · exact card_image_le.trans (by simp [pairs, Nat.card_Icc])
