import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1

namespace OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R2

open Finset

/-- Padding lemma. Two competing k-sets leave room for r-k common extra elements. -/
def H1 : Prop :=
  ∀ (r : ℕ) (A : Finset ℕ), 2 * r ≤ A.card → Erdos425.RProductsDistinct r A →
    ∀ k : ℕ, k ≤ r → Erdos425.RProductsDistinct k A

/-- Bound only the surplus over the actual prime support in a set with
no private prime factors and distinct products at every level through r. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, A ⊆ Icc 1 n →
      (∀ k : ℕ, k ≤ r → Erdos425.RProductsDistinct k A) →
      let P := ((range (n + 1)).filter Nat.Prime).filter fun p => ∃ a ∈ A, p ∣ a
      (∀ a ∈ A, ∀ p ∈ P, p ∣ a → ∃ b ∈ A, b ≠ a ∧ p ∣ b) →
      (A.card - P.card) ^ (2 * r) ≤ K * n ^ (r + 1)

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1.H2 := by
  intro pad core r hr
  obtain ⟨K, N, bound⟩ := core r hr
  refine ⟨K + (2*r)^(2*r), N + 1, ?_⟩
  intro n hn A hA hd
  let used := fun (n : ℕ) (A : Finset ℕ) =>
    ((range (n + 1)).filter Nat.Prime).filter fun p => ∃ a ∈ A, p ∣ a
  by_cases big : 2*r ≤ A.card
  · have levels := pad r A big hd
    have hs : (used n A).card ≤ Nat.primeCounting n := by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      exact card_le_card (filter_subset _ _)
    suffices h : (A.card - (used n A).card) ^ (2*r) ≤ K * n^(r+1) from
      le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left hs A.card) _)
        (h.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    clear hd big hs
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases rep : ∀ a ∈ A, ∀ p ∈ used n A, p ∣ a → ∃ b ∈ A, b ≠ a ∧ p ∣ b
      · exact bound n (by omega) A hA levels rep
      push Not at rep
      obtain ⟨a, ha, p, hp, _, unique⟩ := rep
      have sub := erase_subset a A
      have smaller := ih (A.erase a) (erase_ssubset ha) (sub.trans hA)
        (fun k hk _ _ hS hT => levels k hk (hS.trans sub) (hT.trans sub))
      have drop : used n (A.erase a) ⊆ (used n A).erase p := by
        intro q hq
        obtain ⟨hq', b, hb, hdvd⟩ := mem_filter.mp hq
        obtain ⟨hne, hb'⟩ := mem_erase.mp hb
        refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hq', b, hb', hdvd⟩⟩
        intro e
        subst q
        exact unique b hb' hne hdvd
      apply le_trans _ smaller
      apply Nat.pow_le_pow_left
      have hc := card_le_card drop
      rw [card_erase_of_mem hp] at hc
      rw [card_erase_of_mem ha]
      have := card_pos.mpr ⟨p, hp⟩
      omega
  · calc
      _ ≤ (2*r)^(2*r) := Nat.pow_le_pow_left (by omega) _
      _ ≤ K + (2*r)^(2*r) := Nat.le_add_left _ _
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)

end OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R2
