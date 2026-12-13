import OMAReductions.R_Erdos835_johnson_chromaticNumber_R1

namespace OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R2

open Finset SimpleGraph
open scoped SimpleGraph

/-- Complement closure for one system. This is the even block size case
of the intersection number formula, obtainable by inclusion-exclusion. -/
def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → (k+1).Prime →
    ∀ B : Finset (Fin (2*k)) → Prop, (
    (∀ A, B A → A.card = k) ∧
      ∀ S : Finset (Fin (2*k)), S.card + 1 = k →
        ∃! x, x ∉ S ∧ B (insert x S)) → ∀ A, B A → B Aᶜ

/-- Packing obstruction on the punctured ground set. Among k intersecting
systems two must share a block, even without assuming a partition. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → (k+1).Prime → ∀ (a : Fin (2*k))
    (D : Fin k → Finset (Fin (2*k)) → Prop), (∀ i, (
    (∀ A, (D i) A → a ∉ A ∧ A.card + 1 = k) ∧
      (∀ S : Finset (Fin (2*k)), a ∉ S → S.card + 2 = k →
        ∃! x, x ≠ a ∧ x ∉ S ∧ (D i) (insert x S)) ∧
      ∀ A C, (D i) A → (D i) C → ¬ Disjoint A C)) →
    ∃ i j, i ≠ j ∧ ∃ A, D i A ∧ D j A

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R1.H2 := by
  intro h₁ h₂ k hk hp
  rw [show (k : ℕ∞) + 2 = ((k + 2 : ℕ) : ℕ∞) by simp,
    le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra! h
  obtain ⟨c⟩ := Colorable.mono (show m ≤ k+1 by omega) hm
  let B := fun (i : Fin (k+1)) (A : Finset (Fin (2*k))) =>
    ∃ ha : A.card = k, c ⟨A, ha⟩ = i
  have sys (i : Fin (k+1)) :
      (∀ A, (B i) A → A.card = k) ∧
        ∀ S : Finset (Fin (2*k)), S.card + 1 = k →
          ∃! x, x ∉ S ∧ (B i) (insert x S) := by
    refine ⟨fun A hA => hA.choose, ?_⟩
    intro S hs
    let v := fun x : ↥(Sᶜ) =>
      (⟨insert x.val S, by rw [card_insert_of_notMem (mem_compl.mp x.property), hs]⟩ :
        {A : Finset (Fin (2*k)) // A.card = k})
    have bij : Function.Bijective (fun x => c (v x)) := by
      apply (Fintype.bijective_iff_injective_and_card _).2
      refine ⟨?_, by simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]; omega⟩
      intro x y he
      by_contra ne
      apply c.valid (v := v x) (w := v y) _ he
      apply johnson_adj_iff_ge.mpr
      constructor
      · intro eq
        have hx : x.val ∈ (v y).val := eq ▸ (show x.val ∈ (v x).val from mem_insert_self ..)
        exact ne (Subtype.ext ((mem_insert.mp hx).resolve_right (mem_compl.mp x.property)))
      · exact hs.ge.trans (Nat.add_le_add_right (card_le_card
          (subset_inter (subset_insert ..) (subset_insert ..))) 1)
    obtain ⟨x, hx⟩ := bij.2 i
    refine ⟨x.val, ⟨mem_compl.mp x.property, (v x).property, hx⟩, ?_⟩
    rintro y ⟨hy, _, hyc⟩
    exact congrArg Subtype.val (bij.1 (a₁ := ⟨y, mem_compl.mpr hy⟩) (a₂ := x)
      (hyc.trans hx.symm))
  let a : Fin (2*k) := ⟨0, by omega⟩
  let D := fun (i : Fin k) (A : Finset (Fin (2*k))) =>
    a ∉ A ∧ B i.castSucc (insert a A)
  have der (i : Fin k) :
      (∀ A, (D i) A → a ∉ A ∧ A.card + 1 = k) ∧
        (∀ S : Finset (Fin (2*k)), a ∉ S → S.card + 2 = k →
          ∃! x, x ≠ a ∧ x ∉ S ∧ (D i) (insert x S)) ∧
        ∀ A C, (D i) A → (D i) C → ¬ Disjoint A C := by
    refine ⟨?_, ?_, ?_⟩
    · rintro A ⟨ha, hb⟩
      exact ⟨ha, by simpa [card_insert_of_notMem ha] using (sys _).1 _ hb⟩
    · intro S ha hs
      obtain ⟨x, ⟨hx, hb⟩, hu⟩ := (sys i.castSucc).2 (insert a S)
        (by rw [card_insert_of_notMem ha]; exact hs)
      simp only [mem_insert, not_or] at hx
      refine ⟨x, ⟨hx.1, hx.2, by simp [ha, Ne.symm hx.1], ?_⟩, ?_⟩
      · rwa [insert_comm]
      · rintro y ⟨hy, hys, _, hyb⟩
        exact hu y ⟨by simp [hy, hys], by rwa [insert_comm]⟩
    · rintro A C ⟨ha, hb⟩ ⟨hc, hd⟩ dis
      have he := h₁ k hk hp _ (sys _) _ hb
      obtain ⟨u, hu⟩ := he
      obtain ⟨w, hw⟩ := hd
      apply c.valid (v := ⟨_, u⟩) (w := ⟨_, w⟩) _ (hu.trans hw.symm)
      apply johnson_adj_iff_ge.mpr
      constructor
      · intro eq
        have hm' : a ∈ (insert a A)ᶜ := by
          rw [show (insert a A)ᶜ = insert a C from congrArg Subtype.val eq]
          exact mem_insert_self ..
        simp at hm'
      · have wc := w
        rw [card_insert_of_notMem hc] at wc
        apply wc.ge.trans
        apply Nat.add_le_add_right
        apply card_le_card
        apply subset_inter _ (subset_insert ..)
        intro x hx
        exact mem_compl.mpr (by
          rw [mem_insert]
          exact not_or.mpr ⟨fun e => hc (e ▸ hx), disjoint_left.mp dis.symm hx⟩)
  obtain ⟨i, j, ne, A, ⟨_, _, hi⟩, ⟨_, _, hj⟩⟩ := h₂ k hk hp a D der
  exact ne (Fin.castSucc_injective _ (hi.symm.trans hj))

end OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R2
