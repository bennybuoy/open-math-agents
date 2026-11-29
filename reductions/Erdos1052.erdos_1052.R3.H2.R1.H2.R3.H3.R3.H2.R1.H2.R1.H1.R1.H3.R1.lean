import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1_H3_R1

/-- Bound the number of components with non-unit exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    (n.primeFactors.filter fun q => n.factorization q ≠ 1).card ≤ A

/-- Bound the distinct odd prime divisors of n dividing a shifted prime component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ((n.primeFactors.erase 2).filter fun p =>
      ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ p ∣ q + 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n hn hk U hU g hinj hs _
  let E := U.filter fun p => n.factorization (g p) ≠ 1
  have he : E.card ≤ A := by
    have sub : E.image g ⊆ n.primeFactors.filter fun q => n.factorization q ≠ 1 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hu, hx⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(hs p hu).1, hx⟩
    have eqc : (E.image g).card = E.card := Finset.card_image_of_injOn
      (fun _ hx _ hy => hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
    exact eqc ▸ (Finset.card_le_card sub).trans (ha n hn hk)
  have sub : U \ E ⊆ (n.primeFactors.erase 2).filter fun p =>
      ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ p ∣ q + 1 := by
    intro p hp
    obtain ⟨hu, hne⟩ := Finset.mem_sdiff.mp hp
    have hx : n.factorization (g p) = 1 := by
      by_contra h
      exact hne (Finset.mem_filter.mpr ⟨hu, h⟩)
    exact Finset.mem_filter.mpr ⟨hU hu, g p, (hs p hu).1, hx,
      by simpa [hx] using (hs p hu).2.2⟩
  have hbnd := (Finset.card_le_card sub).trans (hb n hn hk)
  have eqc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p => n.factorization (g p) ≠ 1) U)
  change (U \ E).card + E.card = U.card at eqc
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1_H3_R1
