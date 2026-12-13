import OMAReductions.R_Erdos967_erdos_967_variants_finite_R1

namespace OMA.R_Erdos967_erdos_967_variants_finite_R1_H1_R1

open IntermediateField

/-- The tower formula gives a gain of at least one for a transcendental extension. -/
def H1 : Prop :=
  ∀ (K L : IntermediateField ℚ ℂ) (n : ℕ), K ≤ L → Algebra.trdeg ℚ K = n →
    ∀ x ∈ L, Transcendental K x → ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ L

/-- Only tuples with every single deletion of exact expected rank need be tested.
For some deletion, one of the two missing coordinates must escape algebraic closure. -/
def H2 : Prop :=
  ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), LinearIndependent ℚ z →
    (∀ i : Fin (n + 1), Algebra.trdeg ℚ (adjoin ℚ (Set.range (z ∘ i.succAbove) ∪ Set.range (Complex.exp ∘ (z ∘ i.succAbove)))) = n) →
    ∃ i : Fin (n + 1), Transcendental (adjoin ℚ (Set.range (z ∘ i.succAbove) ∪ Set.range (Complex.exp ∘ (z ∘ i.succAbove)))) (z i) ∨
      Transcendental (adjoin ℚ (Set.range (z ∘ i.succAbove) ∪ Set.range (Complex.exp ∘ (z ∘ i.succAbove)))) (Complex.exp (z i))

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_finite_R1.H1 := by
  intro grow escape
  unfold OMA.R_Erdos967_erdos_967_variants_finite_R1.H1
  intro n
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    change ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))
    have sub (i : Fin (n + 1)) : adjoin ℚ (Set.range (z ∘ i.succAbove) ∪ Set.range (Complex.exp ∘ (z ∘ i.succAbove))) ≤ adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) := by
      apply adjoin.mono
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl ⟨i.succAbove j, rfl⟩
      · exact Or.inr ⟨i.succAbove j, rfl⟩
    by_contra! bad
    have upper : Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) ≤ n := by
      generalize Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) = c at bad ⊢
      lift c to ℕ using bad.trans Cardinal.natCast_lt_aleph0
      exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast bad)
    have tight (i : Fin (n + 1)) :
        Algebra.trdeg ℚ (adjoin ℚ (Set.range (z ∘ i.succAbove) ∪ Set.range (Complex.exp ∘ (z ∘ i.succAbove)))) = n := by
      apply le_antisymm _ (ih _ (hz.comp i.succAbove Fin.succAbove_right_injective))
      exact (trdeg_le_of_injective (inclusion (sub i)) (inclusion_injective _)).trans upper
    obtain ⟨i, hi | hi⟩ := escape n z hz tight
    · exact bad.not_ge (grow _ _ n (sub i) (tight i) (z i)
        (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)) hi)
    · exact bad.not_ge (grow _ _ n (sub i) (tight i) (Complex.exp (z i))
        (subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)) hi)

end OMA.R_Erdos967_erdos_967_variants_finite_R1_H1_R1
