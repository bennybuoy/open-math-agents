import OMAReductions.R_Erdos101_erdos_101_R16_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by exact lt_trans (by positivity) hk)
  refine ⟨k, fun S => ?_⟩
  obtain ⟨u, hu⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : ↥S.offDiag => i.val.1 - i.val.2)
    (fun i => sub_ne_zero.mpr (Finset.mem_offDiag.mp i.property).2.2)
  have hi : Set.InjOn u (↑S : Set ℝ²) := by
    intro p hp q hq he
    by_contra hn
    exact hu ⟨(p,q), Finset.mem_offDiag.mpr ⟨hp,hq,hn⟩⟩ (by
      change u (p - q) = 0
      rw [map_sub, he, sub_self])
  let e := ((S.image u).orderIsoOfFin (Finset.card_image_of_injOn hi)).symm
  let r (p : ℝ²) := if h : p ∈ S then
    (e ⟨u p, Finset.mem_image_of_mem u h⟩).val else 0
  have hr (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ S) :
      r p ≤ r q ↔ u p ≤ u q := by
    simp only [r, dif_pos hp, dif_pos hq, ← Fin.le_def, OrderIso.le_iff_le]
    rfl
  let w := S.card / k + 1
  have hw : 0 < w := Nat.succ_pos _
  have hn : S.card < k * w := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self _)
  let f (p : ℝ²) : Fin k := ⟨r p / w, by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    unfold r
    split
    · exact lt_trans (Fin.isLt _) hn
    · exact Nat.zero_lt_of_lt hn⟩
  refine ⟨f, ⟨u, ?_⟩, ?_⟩
  · intro p hp q hq hlt
    exact lt_of_not_ge fun h => hlt.not_ge
      (show r q / w ≤ r p / w from Nat.div_le_div_right ((hr q hq p hp).mpr h))
  -- Include the diagonal and encode the second point by its position in the block.
  let P := fun pq : ℝ² × ℝ² => f pq.1 = f pq.2
  have hb : ((S ×ˢ S).filter P).card ≤ (S ×ˢ Finset.range w).card := by
    apply Finset.card_le_card_of_injOn (fun pq => (pq.1, r pq.2 % w))
    · intro a ha
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1,
        Finset.mem_range.mpr (Nat.mod_lt _ hw)⟩
    intro a ha b hb he
    obtain ⟨ha, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hfb⟩ := Finset.mem_filter.mp hb
    have h₁ : a.1 = b.1 := congrArg (fun z : ℝ² × ℕ => z.1) he
    have h₂ : r a.2 % w = r b.2 % w := congrArg Prod.snd he
    have hd : r a.2 / w = r b.2 / w :=
      congrArg Fin.val (show f a.2 = f b.2 from hfa.symm.trans ((congrArg f h₁).trans hfb))
    have heq := Nat.mod_add_div (r a.2) w
    rw [h₂, hd, Nat.mod_add_div] at heq
    have ha' := (Finset.mem_product.mp ha).2
    have hb' := (Finset.mem_product.mp hb).2
    exact Prod.ext h₁ (hi ha' hb' (le_antisymm ((hr _ ha' _ hb').mp heq.ge)
      ((hr _ hb' _ ha').mp heq.le)))
  have diag : S.diag.filter P = S.diag := by
    apply Finset.filter_true_of_mem
    intro a ha
    exact congrArg f (Finset.mem_diag.mp ha).2
  rw [← Finset.diag_union_offDiag, Finset.filter_union, diag,
    Finset.card_union_of_disjoint (S.disjoint_diag_offDiag.mono_right
      (Finset.filter_subset _ _)), Finset.diag_card, Finset.card_product,
    Finset.card_range, show w = S.card / k + 1 from rfl, Nat.mul_add, Nat.mul_one] at hb
  have hc : (S.offDiag.filter P).card ≤ S.card * (S.card / k) := by omega
  have hd : (↑(S.card / k) : ℝ) * k ≤ S.card := by
    exact_mod_cast Nat.div_mul_le_self S.card k
  have he := (div_lt_iff₀ hε).mp hk
  have hm : (↑(S.card / k) : ℝ) ≤ ε * S.card := by
    nlinarith [mul_le_mul_of_nonneg_left hd hε.le,
      mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) (S.card / k))]
  calc
    _ ≤ (S.card : ℝ) * ↑(S.card / k) := by exact_mod_cast hc
    _ ≤ S.card * (ε * S.card) := by gcongr
    _ = _ := by ring
