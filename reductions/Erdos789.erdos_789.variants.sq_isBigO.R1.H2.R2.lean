import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R2

/-- Arithmetic separation of sums of residues in [k*d,(k+1)*d].
For r < s ≤ k the upper endpoint for r is below the lower endpoint
for s, and both sums are below the modulus. -/
def H1 : Prop :=
  ∀ k d m r s x y : ℕ, 0 < d → k * ((k+1)*d) < m →
    r ≤ k → s ≤ k →
    r * (k*d) ≤ x → x ≤ r * ((k+1)*d) →
    s * (k*d) ≤ y → y ≤ s * ((k+1)*d) →
    (x : ZMod m) = (y : ZMod m) → r = s

/-- The remaining extraction problem for sets with no concentration
in any of the indicated intervals under any cyclic homomorphism. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    let k := A.card.sqrt + 1
    (∀ d m : ℕ, 0 < d → k * ((k+1)*d) < m → ∀ u : ZMod m,
      (A.filter fun (a : ℤ) => (u * (a : ZMod m)).val ∈ Finset.Icc (k*d) ((k+1)*d)).card < k) →
    ∃ B ⊆ A, A.card ≤ K * B.card ^ 2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

theorem main : H1 → H2 → OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H2 := by
  intro sep sparse
  obtain ⟨K, hK, hs⟩ := sparse
  refine ⟨K, hK, ?_⟩
  intro A hA
  let k := A.card.sqrt + 1
  by_cases h : ∀ d m : ℕ, 0 < d → k * ((k+1)*d) < m → ∀ u : ZMod m,
      (A.filter fun (a : ℤ) => (u * (a : ZMod m)).val ∈ Finset.Icc (k*d) ((k+1)*d)).card < k
  · exact hs A hA h
  push Not at h
  obtain ⟨d, m, hd, hm, u, hu⟩ := h
  letI : NeZero m := ⟨(lt_of_le_of_lt (Nat.zero_le _) hm).ne'⟩
  obtain ⟨B, hb, hc⟩ := Finset.exists_subset_card_eq hu
  refine ⟨B, hb.trans (Finset.filter_subset _ _), ?_, ?_⟩
  · rw [hc]
    exact (Nat.lt_succ_sqrt' A.card).le.trans (Nat.le_mul_of_pos_left _ hK)
  let f : ℤ → ℕ := fun a => (u * (a : ZMod m)).val
  have bounds (D : Finset ℤ) (hD : D ⊆ B) :
      D.card * (k*d) ≤ ∑ a ∈ D, f a ∧ (∑ a ∈ D, f a) ≤ D.card * ((k+1)*d) := by
    have mem (a : ℤ) (ha : a ∈ D) : k*d ≤ f a ∧ f a ≤ (k+1)*d :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp (hb (hD ha))).2
    constructor
    · simpa using Finset.sum_le_sum (s := D) (fun a ha => (mem a ha).1)
    · simpa using Finset.sum_le_sum (s := D) (fun a ha => (mem a ha).2)
  have liftSum (D : Finset ℤ) :
      ((∑ a ∈ D, f a : ℕ) : ZMod m) = u * ((∑ a ∈ D, a : ℤ) : ZMod m) := by
    simp only [f, Nat.cast_sum, ZMod.natCast_zmod_val, Int.cast_sum, Finset.mul_sum]
  intro T ht S hs' _ he
  apply sep k d m T.card S.card (∑ a ∈ T, f a) (∑ a ∈ S, f a) hd hm
    ((Finset.card_le_card ht).trans hc.le) ((Finset.card_le_card hs').trans hc.le)
    (bounds T ht).1 (bounds T ht).2 (bounds S hs').1 (bounds S hs').2
  rw [liftSum, liftSum, he]

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R2
