import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R3

namespace OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3_H1_R1

open SimpleGraph Filter
open scoped Classical

/-- Finite maximal independent set lemma. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), ∃ S : Set V, ((∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧
  ∀ x ∉ S, ∃ y ∈ S, H.Adj x y)

/-- Sparse hosts for the fractional extension problem. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Fintype.card V = k →
      H.IsRegularOfDegree 3 → ∀ S : Set V, ((∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧
  ∀ x ∉ S, ∃ y ∈ S, H.Adj x y) →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        (F.edgeSet.ncard : ℝ) ≤ (k : ℝ) ^ (3 / 2 + δ : ℝ) ∧
        let P := fun G : SimpleGraph (Fin m) =>
          ∃ (f : (↥(Sᶜ) : Type) → Fin m) (D : ℕ) (w : S → Fin m → ℕ),
            Function.Injective f ∧
            (∀ x y : ↥(Sᶜ), H.Adj x.val y.val → G.Adj (f x) (f y)) ∧
            0 < D ∧ (∀ x, D ≤ ∑ z, w x z) ∧ (∀ z, ∑ x, w x z ≤ D) ∧
            ∀ x z, 0 < w x z → ∀ y, z ≠ f y ∧ (H.Adj x.val y.val → G.Adj z (f y))
        ∀ R : SimpleGraph (Fin m), R ≤ F → P R ∨ P (F \ R)

theorem roundDemand {A B : Type} [Fintype A] [Fintype B] (w : A → B → ℕ)
    (D : ℕ) (hd : 0 < D) (hr : ∀ x, D ≤ ∑ z, w x z)
    (hc : ∀ z, ∑ x, w x z ≤ D) :
    ∃ g : A → B, Function.Injective g ∧ ∀ x, 0 < w x (g x) := by
  let t : A → Finset B := fun x => Finset.univ.filter fun z => 0 < w x z
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      s.card * D = ∑ _x ∈ s, D := by simp
      _ ≤ ∑ x ∈ s, ∑ z, w x z := Finset.sum_le_sum fun x _ => hr x
      _ = ∑ x ∈ s, ∑ z ∈ s.biUnion t, w x z := by
        apply Finset.sum_congr rfl
        intro x hx
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        exact Nat.eq_zero_of_not_pos fun hp =>
          hz (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
      _ = ∑ z ∈ s.biUnion t, ∑ x ∈ s, w x z := Finset.sum_comm
      _ ≤ ∑ _z ∈ s.biUnion t, D := by
        apply Finset.sum_le_sum
        intro z _
        exact (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (hc z)
      _ = _ := by simp
  obtain ⟨g, hg, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨g, hg, fun x => (Finset.mem_filter.mp (ht x)).2⟩

theorem extendCopy {V : Type} [Fintype V] {m : ℕ} {H : SimpleGraph V} {S : Set V}
    {G : SimpleGraph (Fin m)} (hs : ((∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧
  ∀ x ∉ S, ∃ y ∈ S, H.Adj x y)) (h : (∃ (f : (↥(Sᶜ) : Type) → Fin m) (D : ℕ) (w : S → Fin m → ℕ),
    Function.Injective f ∧
    (∀ x y : ↥(Sᶜ), H.Adj x.val y.val → G.Adj (f x) (f y)) ∧
    0 < D ∧ (∀ x, D ≤ ∑ z, w x z) ∧ (∀ z, ∑ x, w x z ≤ D) ∧
    ∀ x z, 0 < w x z → ∀ y, z ≠ f y ∧ (H.Adj x.val y.val → G.Adj z (f y)))) :
    H.IsContained G := by
  obtain ⟨f, D, w, hf, he, hd, hr, hc, hw⟩ := h
  obtain ⟨g, hg, hp⟩ := roundDemand w D hd hr hc
  have ok := fun x => hw x (g x) (hp x)
  let p : V → Fin m := fun x => if hx : x ∈ S then g ⟨x, hx⟩ else f ⟨x, hx⟩
  have inj : Function.Injective p := by
    intro x y hxy
    unfold p at hxy
    split at hxy <;> split at hxy
    · exact congrArg Subtype.val (hg hxy)
    · exact ((ok _ _).1 hxy).elim
    · exact ((ok _ _).1 hxy.symm).elim
    · exact congrArg Subtype.val (hf hxy)
  refine ⟨⟨⟨p, ?_⟩, inj⟩⟩
  intro x y hxy
  change G.Adj (p x) (p y)
  unfold p
  split <;> split
  · exact (hs.1 x ‹x ∈ S› y ‹y ∈ S› hxy).elim
  · exact (ok _ _).2 hxy
  · exact ((ok _ _).2 hxy.symm).symm
  · exact he _ _ hxy

theorem main : H1 → H2 → OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H1 := by
  intro splitGraph hosts δ hδ
  filter_upwards [hosts δ hδ] with k hk
  intro V inst H hcard hreg
  obtain ⟨S, hs⟩ := splitGraph V H
  obtain ⟨m, F, hb, hF⟩ := hk V H hcard hreg S hs
  exact ⟨m, F, hb, fun R hr => (hF R hr).imp (extendCopy hs) (extendCopy hs)⟩

end OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3_H1_R1
