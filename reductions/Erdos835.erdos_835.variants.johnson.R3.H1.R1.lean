import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R3

open Finset Polynomial

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R3_H1_R1

/-- Only stars through zero are constrained. Deleting zero gives a partition
of the 15-subsets of 31 points into Steiner systems S(14,15,31). -/
def H1 : Prop :=
  ∃ d : Finset (Fin 32) → ZMod 17,
    ∀ T : Finset (Fin 32), T.card = 15 → 0 ∈ T →
      ∀ z : ZMod 17, ∃ a ∈ Tᶜ, d (insert a T) = z

/-- Single-design disjointness lemma. After deleting zero, a nonblock S
has a disjoint block. Inclusion-exclusion over S counts these blocks:
the counts through proper subsets are fixed by the design parameters,
and the last term is minus the indicator of S. -/
def H2 : Prop :=
  ∀ B : Finset (Fin 32) → Prop,
    (∀ T : Finset (Fin 32), T.card = 15 → 0 ∈ T →
      ∃! a : Fin 32, a ∈ Tᶜ ∧ B (insert a T)) →
    ∀ S : Finset (Fin 32), S.card = 15 → 0 ∉ S → ¬ B (insert 0 S) →
      ∃ a ∈ Sᶜ, a ≠ 0 ∧ B ((insert a S)ᶜ)

/-- The prime field factorization, independent of the design. -/
def H3 : Prop :=
  (∏ z : ZMod 17, (X - C z)) = X^17 - X

lemma injective_star (S : Finset (Fin 32)) (hs : S.card = 15)
    (f : Fin 32 → ZMod 17) (cover : ∀ z, ∃ a ∈ Sᶜ, f a = z) :
    Set.InjOn f (Sᶜ : Finset (Fin 32)) := by
  have e : Sᶜ.image f = univ := eq_univ_of_forall fun z => mem_image.mpr (cover z)
  apply card_image_iff.mp
  rw [e, card_univ, ZMod.card, card_compl, Fintype.card_fin, hs]

theorem main : H1 → H2 → H3 → OMA.R_Erdos835_erdos_835_variants_johnson_R3.H1 := by
  rintro ⟨d, hd⟩ disj factor
  let c (U : Finset (Fin 32)) := if 0 ∈ U then d U else d Uᶜ
  refine ⟨16, by decide, by decide, c, ?_⟩
  intro S hS
  change Finset (Fin 32) at S
  change S.card + 1 = 16 at hS
  have hs : S.card = 15 := by omega
  have cover : ∀ z : ZMod 17, ∃ a ∈ Sᶜ, c (insert a S) = z := by
    intro z
    by_cases h : 0 ∈ S
    · obtain ⟨a, ha, he⟩ := hd S hs h z
      exact ⟨a, ha, by simp [c, h, he]⟩
    by_cases hz : d (insert 0 S) = z
    · exact ⟨0, mem_compl.mpr h, by simp [c, hz]⟩
    have design : ∀ T : Finset (Fin 32), T.card = 15 → 0 ∈ T →
        ∃! a : Fin 32, a ∈ Tᶜ ∧ d (insert a T) = z := by
      intro T ht h0
      obtain ⟨a, ha, he⟩ := hd T ht h0 z
      exact ⟨a, ⟨ha, he⟩, fun b hb =>
        injective_star T ht (fun i => d (insert i T)) (hd T ht h0)
          hb.1 ha (hb.2.trans he.symm)⟩
    obtain ⟨a, ha, hn, he⟩ := disj (fun U => d U = z) design S hs h hz
    exact ⟨a, ha, (if_neg (show 0 ∉ insert a S by simp [Ne.symm hn, h])).trans he⟩
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  change ∃ g : Polynomial (ZMod 17), 2 * g.natDegree < 17 ∧ g.derivative ≠ 0 ∧ (∏ a ∈ Sᶜ, (X - C (c (insert a S)))) = X^17 + g
  refine ⟨-X, ?_, ?_, ?_⟩
  · simp
  · simp
  · change (∏ a ∈ Sᶜ, (X - C (c (insert a S)))) = X^17 + -X
    rw [← sub_eq_add_neg, ← factor]
    exact prod_bij (fun a _ => c (insert a S)) (fun _ _ => mem_univ _)
      (fun _ ha _ hb e => injective_star S hs (fun i => c (insert i S)) cover ha hb e)
      (fun z _ => by obtain ⟨a, ha, he⟩ := cover z; exact ⟨a, ha, he⟩) (fun _ _ => rfl)

end OMA.R_Erdos835_erdos_835_variants_johnson_R3_H1_R1
