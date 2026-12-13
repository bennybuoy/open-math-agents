import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1

open Finset
open scoped EuclideanGeometry Classical


/-- The directed edges at one length have distinct initial points. -/
def H1 : Prop := ∀ (k : ℕ) (A : Finset (ℝ^k)), (A : Set (ℝ^k)).IsIsoscelesFree →
  ∀ d : ℝ, ((A.offDiag.filter fun e => dist e.1 e.2 = d)).card ≤ A.card

theorem matching : H1 := by
  intro k A hf d
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_offDiag.mp (mem_filter.mp he).1).1
  · rintro ⟨x,y⟩ he ⟨z,w⟩ hg (h : x = z)
    subst z
    obtain ⟨he,hd⟩ := mem_filter.mp he
    obtain ⟨hg,hl⟩ := mem_filter.mp hg
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp he
    obtain ⟨_,hw,hxw⟩ := mem_offDiag.mp hg
    by_cases h : y = w
    · rw [h]
    exact False.elim (hf hx hy hw hxy h hxw
      (Or.inr (Or.inr ((dist_comm w x).trans (hl.trans hd.symm)))))

/-- At all but sublinearly many lengths a single displacement up to sign
covers all but at most n/r directed edges. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ r s : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^k),
  N ≤ A.card → (A : Set (ℝ^k)).IsIsoscelesFree →
  s * ((distanceSet A).filter fun d => ∀ v : ℝ^k,
    A.card < r * (((A.offDiag.filter fun e => dist e.1 e.2 = d)).filter fun e =>
      ¬ (e.1 - e.2 = v ∨ e.2 - e.1 = v)).card).card ≤ A.card

theorem cover {k : ℕ} (F : Finset ((ℝ^k) × (ℝ^k))) (v : ℝ^k) :
    ((F ×ˢ F).filter fun p =>
      ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card ≤
    2 * (F.filter fun e => ¬ (e.1 - e.2 = v ∨ e.2 - e.1 = v)).card * F.card := by
  let B := F.filter fun e => ¬ (e.1 - e.2 = v ∨ e.2 - e.1 = v)
  refine le_trans (b := ((B ×ˢ F) ∪ (F ×ˢ B)).card) (card_le_card ?_) ?_
  · intro p hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    apply mem_union.mpr
    by_cases h : p.1.1 - p.1.2 = v ∨ p.1.2 - p.1.1 = v
    · right
      refine mem_product.mpr ⟨ha, mem_filter.mpr ⟨hb, fun g => hn ?_⟩⟩
      rcases h with h|h <;> rcases g with g|g
      · exact Or.inl (h.trans g.symm)
      · exact Or.inr (h.trans g.symm)
      · right
        rw [← neg_sub p.1.2, ← neg_sub p.2.1, h, g]
      · left
        rw [← neg_sub p.1.2, ← neg_sub p.2.2, h, g]
    exact Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hb⟩)
  · apply (card_union_le ..).trans
    rw [card_product, card_product]
    change B.card * F.card + F.card * B.card ≤ 2 * B.card * F.card
    exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H2 := by
  intro h₁ h₂ k hk t
  obtain ⟨N,hN⟩ := h₂ k hk (4*t) (2*t)
  refine ⟨N, ?_⟩
  intro A hn hf
  let D := distanceSet A
  let bad := fun d : ℝ => ∀ v : ℝ^k, A.card < 4*t *
    (((A.offDiag.filter fun e => dist e.1 e.2 = d)).filter fun e => ¬ (e.1 - e.2 = v ∨ e.2 - e.1 = v)).card
  let C := fun d : ℝ => ((((A.offDiag.filter fun e => dist e.1 e.2 = d)) ×ˢ ((A.offDiag.filter fun e => dist e.1 e.2 = d))).filter fun p =>
    ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card
  change t * (∑ d ∈ D, C d) ≤ A.card^3
  have hb : 2*t*(D.filter bad).card ≤ A.card := hN A hn hf
  have hs : ∑ d ∈ D, ((A.offDiag.filter fun e => dist e.1 e.2 = d)).card ≤ A.card^2 := by
    have he : A.offDiag.card = ∑ d ∈ D, ((A.offDiag.filter fun e => dist e.1 e.2 = d)).card :=
      card_eq_sum_card_image (fun p : (ℝ^k) × (ℝ^k) => dist p.1 p.2) A.offDiag
    rw [← he, offDiag_card, pow_two]
    omega
  have hsum : 2*t*(∑ d ∈ D, C d) ≤ A.card * (∑ d ∈ D, ((A.offDiag.filter fun e => dist e.1 e.2 = d)).card) +
      ∑ d ∈ D, (if bad d then 2*t*A.card^2 else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d _
    split
    next h =>
      apply le_add_left
      apply Nat.mul_le_mul_left
      apply (card_filter_le ..).trans
      rw [card_product, pow_two]
      exact Nat.mul_le_mul (h₁ k A hf d) (h₁ k A hf d)
    next h =>
      unfold bad at h
      obtain ⟨v,hv⟩ := not_forall.mp h
      replace hv := le_of_not_gt hv
      rw [add_zero]
      apply (Nat.mul_le_mul_left (2*t) (cover ((A.offDiag.filter fun e => dist e.1 e.2 = d)) v)).trans
      rw [← mul_assoc, ← mul_assoc, show 2*t*2 = 4*t by ring]
      exact Nat.mul_le_mul_right _ hv
  rw [← sum_filter, sum_const, smul_eq_mul] at hsum
  nlinarith only [hsum, Nat.mul_le_mul_left A.card hs, Nat.mul_le_mul_right (A.card^2) hb]

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1
