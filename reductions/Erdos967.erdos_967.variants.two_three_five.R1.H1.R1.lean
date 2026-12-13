import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R1

namespace OMA.R_Erdos967_erdos_967_variants_two_three_five_R1_H1_R1

open IntermediateField

/-- Schanuel in dimension five. -/
def H1 : Prop :=
  ∀ z : Fin 5 → ℂ, LinearIndependent ℚ z → 5 ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- In the equality case, the algebraic closure of the five-pair field
contains no further independent exponential pair. -/
def H2 : Prop :=
  ∀ z : Fin 6 → ℂ, LinearIndependent ℚ z →
    let y : Fin 5 → ℂ := z ∘ Fin.castSucc
    let E := adjoin ℚ (Set.range y ∪ Set.range (Complex.exp ∘ y))
    Algebra.trdeg ℚ E = 5 →
    IsAlgebraic E (z 5) → ¬ IsAlgebraic E (Complex.exp (z 5))

/-- A field tower squeezed between consecutive finite ranks stabilizes. -/
def H3 : Prop :=
  ∀ (E F : IntermediateField ℚ ℂ), E ≤ F →
    5 ≤ Algebra.trdeg ℚ E → Algebra.trdeg ℚ F < 6 →
    Algebra.trdeg ℚ E = 5 ∧ ∀ x ∈ F, IsAlgebraic E x

lemma tower : H3 := by
  intro E F h hE hF
  let i : E →ₐ[ℚ] F := inclusion h
  let _ : Algebra E F := i.toAlgebra
  have : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq fun q => (i.commutes q).symm
  have ht := trdeg_add_eq ℚ E (A := F)
  rw [← ht] at hF
  have hz : Algebra.trdeg E F = 0 := by
    by_contra hn
    apply hF.not_ge
    have hle := add_le_add hE (Cardinal.one_le_iff_ne_zero.mpr hn)
    norm_num at hle
    exact hle
  rw [hz, add_zero] at hF
  have hu : Algebra.trdeg ℚ E ≤ (↑(5 : ℕ) : Cardinal) :=
    Cardinal.lt_natCast_add_one_iff.mp (by norm_num; exact hF)
  have : Algebra.IsAlgebraic E F := trdeg_eq_zero_iff.mp hz
  refine ⟨le_antisymm (by simpa using hu) hE, ?_⟩
  intro x hx
  let g : F →ₐ[E] ℂ := { F.val.toRingHom with commutes' := fun _ => rfl }
  exact (Algebra.IsAlgebraic.isAlgebraic (R := E) (⟨x, hx⟩ : F)).algHom g

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos967_erdos_967_variants_two_three_five_R1.H1 := by
  intro lower exclude stabilize z hz
  let y : Fin 5 → ℂ := z ∘ Fin.castSucc
  have hy : LinearIndependent ℚ y := hz.comp Fin.castSucc (Fin.castSucc_injective 5)
  have h : adjoin ℚ (Set.range y ∪ Set.range (Complex.exp ∘ y)) ≤
      adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) := by
    apply adjoin.mono
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i.castSucc, rfl⟩
    · exact Or.inr ⟨i.castSucc, rfl⟩
  by_contra! bad
  obtain ⟨he, ha⟩ := stabilize _ _ h (lower y hy) (by simpa using bad)
  apply exclude z hz he
  · exact ha _ (subset_adjoin ℚ _ (Or.inl ⟨5, rfl⟩))
  · exact ha _ (subset_adjoin ℚ _ (Or.inr ⟨5, rfl⟩))

end OMA.R_Erdos967_erdos_967_variants_two_three_five_R1_H1_R1
