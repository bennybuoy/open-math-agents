import OMAReductions.R_Erdos101_erdos_101_R3_H2_R13_H2_R1

/-! Dependent random choice by double counting ordered triples. -/

open Finset
open scoped Classical

private lemma triple_count {β : Type} (X : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset β)
    (F : β → Finset (EuclideanSpace ℝ (Fin 2))) (sub : ∀ b ∈ S, F b ⊆ X) :
    (∑ t ∈ X ×ˢ (X ×ˢ X), (S.filter fun b =>
      t ∈ F b ×ˢ (F b ×ˢ F b)).card) = ∑ b ∈ S, (F b).card ^ 3 := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  have h : ((X ×ˢ (X ×ˢ X)).filter fun t => t ∈ F b ×ˢ (F b ×ˢ F b)) =
      F b ×ˢ (F b ×ˢ F b) := by
    ext t
    simp only [mem_filter, mem_product]
    exact and_iff_right_of_imp fun w => ⟨sub b hb w.1, sub b hb w.2.1, sub b hb w.2.2⟩
  rw [h, card_product, card_product, ← card_eq_sum_ones]
  ring

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R13_H2_R1.H1 := by
  intro d D hd
  let c := 2 * d ^ 3
  refine ⟨c ^ 2 * D ^ 3 + 1, ?_⟩
  intro X G k large budget deg
  have pos : 0 < X.card := by omega
  have cost : c * k ^ 3 ≤ X.card ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = c ^ 2 * (k ^ 2) ^ 3 := by ring
      _ ≤ c ^ 2 * (D * X.card) ^ 3 := by gcongr
      _ = c ^ 2 * D ^ 3 * X.card ^ 3 := by ring
      _ ≤ X.card * X.card ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let T := X ×ˢ (X ×ˢ X)
  let A := fun t => X.filter fun x => t ∈ G x ×ˢ (G x ×ˢ G x)
  let F := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => G p.1 ∩ G p.2
  let B := (X ×ˢ X).filter fun p => (F p).card < k
  let E := fun t => B.filter fun p => t ∈ F p ×ˢ (F p ×ˢ F p)
  have gain : 2 * X.card ^ 4 ≤ c * ∑ t ∈ T, (A t).card := by
    unfold A T
    rw [triple_count X X G (fun x hx => (deg x hx).1), mul_sum]
    calc
      _ = ∑ _x ∈ X, 2 * X.card ^ 3 := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        unfold c
        rw [mul_assoc, ← mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (deg x hx).2 3)
  have loss : c * (∑ t ∈ T, (E t).card) ≤ X.card ^ 4 := by
    have sub : ∀ p ∈ B, F p ⊆ X := by
      intro p hp
      exact inter_subset_left.trans (deg p.1 (mem_product.mp (mem_filter.mp hp).1).1).1
    unfold E T
    rw [triple_count X B F sub, mul_sum]
    calc
      _ ≤ ∑ _p ∈ B, X.card ^ 2 := by
        refine sum_le_sum fun p hp => le_trans ?_ cost
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_filter.mp hp).2.le 3)
      _ = B.card * X.card ^ 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ (X ×ˢ X).card * X.card ^ 2 := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = _ := by rw [card_product]; ring
  have pick : ∃ t ∈ T, X.card + c * (E t).card ≤ c * (A t).card := by
    by_contra! h
    have ne : T.Nonempty := card_pos.mp (by unfold T; rw [card_product, card_product]; positivity)
    have lt := sum_lt_sum_of_nonempty ne h
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at lt
    have eq : T.card * X.card = X.card ^ 4 := by
      unfold T
      rw [card_product, card_product]
      ring
    omega
  obtain ⟨t, _, ht⟩ := pick
  let Y := A t \ (E t).image Prod.fst
  have inc : Y ⊆ A t := sdiff_subset
  have sub : Y ⊆ X := inc.trans (filter_subset _ _)
  refine ⟨Y, sub, ?_, ?_⟩
  · have bound : (A t).card ≤ Y.card + (E t).card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
    have hh := Nat.mul_le_mul_left c bound
    rw [mul_add] at hh
    change X.card ≤ c * Y.card
    omega
  · intro x hx y hy _
    by_contra! bad
    apply (mem_sdiff.mp hx).2
    refine mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨sub hx, sub hy⟩, bad⟩, ?_⟩, rfl⟩
    have a := (mem_filter.mp (inc hx)).2
    have b := (mem_filter.mp (inc hy)).2
    simp only [F, mem_product, mem_inter] at a b ⊢
    exact ⟨⟨a.1,b.1⟩, ⟨a.2.1,b.2.1⟩, ⟨a.2.2,b.2.2⟩⟩
