import OMAReductions.R_Erdos890_erdos_890_parts_a_R1

namespace OMA.R_Erdos890_erdos_890_parts_a_R1_H1_R1

open Finset
open scoped Classical

/-- Open lower bound for the joint support of the von Mangoldt functions.
Only an unbounded ratio to the elementary proper-power bound is needed. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
  (∀ B : ℕ, ∃ t ≥ B, ∀ p : ℕ, p.Prime → p ≤ B →
    ¬ p ∣ t ∧ ∀ i : ℕ, 0 < i → i < k → ¬ p ∣ (k.factorial^2/i)*t+1) →
  ∀ C : ℕ, ∃ X : ℕ,
  let form := fun i t : ℕ => if i = 0 then t else (k.factorial ^ 2 / i) * t + 1
  let packets := (range (X + 1)).filter fun t =>
    ∀ i ∈ range k, form i t ≤ X ∧ IsPrimePow (form i t)
  C * (Nat.sqrt X * Nat.log 2 X + 1) < packets.card

/-- Elementary counting problem. Encode each proper prime power by its
base in [1, √X] and exponent in [1, log₂ X]. -/
def H2 : Prop := ∀ X : ℕ,
  let exceptions := (range (X + 1)).filter fun n => IsPrimePow n ∧ ¬ n.Prime
  exceptions.card ≤ Nat.sqrt X * Nat.log 2 X

theorem main : H1 → H2 → OMA.R_Erdos890_erdos_890_parts_a_R1.H1 := by
  intro lower upper k hk localSieve M
  obtain ⟨X, hX⟩ := lower k hk localSieve (M + k)
  let form := fun i t : ℕ => if i = 0 then t else (k.factorial ^ 2 / i) * t + 1
  let packets := (range (X + 1)).filter fun t =>
    ∀ i ∈ range k, form i t ≤ X ∧ IsPrimePow (form i t)
  let exceptions := (range (X + 1)).filter fun n => IsPrimePow n ∧ ¬ n.Prime
  let errorBound := Nat.sqrt X * Nat.log 2 X
  change (M + k) * (errorBound + 1) < packets.card at hX
  have inj (i : ℕ) (hi : i ∈ range k) : Function.Injective (form i) := by
    by_cases hz : i = 0
    · simp [form, hz, Function.Injective]
    have hd : i ∣ k.factorial ^ 2 :=
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hz) (mem_range.mp hi).le).trans
        (dvd_pow_self _ (by decide : 2 ≠ 0))
    have hp := Nat.div_pos (Nat.le_of_dvd (pow_pos (Nat.factorial_pos k) 2) hd)
      (Nat.pos_of_ne_zero hz)
    intro a b hab
    simp only [form, if_neg hz] at hab
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel hab)
  let bad := fun i : ℕ => packets.filter fun t => ¬ (form i t).Prime
  have bound : ((range k).biUnion bad).card ≤ k * errorBound := by
    apply (card_biUnion_le_card_mul (range k) bad (errorBound) ?_).trans
    · simp
    intro i hi
    refine le_trans (b := exceptions.card) ?_ (upper X)
    rw [← card_image_of_injective (bad i) (inj i hi)]
    apply card_le_card
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    obtain ⟨htp, hnp⟩ := mem_filter.mp ht
    obtain ⟨hle, hpow⟩ := (mem_filter.mp htp).2 i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpow, hnp⟩
  have outside : ¬ packets ⊆ range M ∪ (range k).biUnion bad := by
    intro h
    have hc := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at hc
    simp only [add_mul, mul_add, mul_one] at hX
    omega
  obtain ⟨t, ht, hout⟩ := not_subset.mp outside
  have hprime : ∀ i ∈ range k, (form i t).Prime := by
    intro i hi
    by_contra h
    exact hout (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ht, h⟩⟩))
  refine ⟨t, le_of_not_gt (fun h => hout (mem_union_left _ (mem_range.mpr h))), ?_, ?_⟩
  · simpa [form] using hprime 0 (mem_range.mpr (by omega))
  · intro i hi hik
    simpa [form, hi.ne'] using hprime i (mem_range.mpr hik)

end OMA.R_Erdos890_erdos_890_parts_a_R1_H1_R1
