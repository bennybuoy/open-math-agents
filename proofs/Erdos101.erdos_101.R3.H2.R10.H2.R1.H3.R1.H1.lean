import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1

open Finset
open scoped BigOperators

private lemma row_count {P : Type} [DecidableEq P] (S R : Finset P)
    (sub : R ⊆ S) (four : R.card = 4) (extc : (S → Fin 4) → P → Fin 4)
    (agree : ∀ c (x : S), extc c x = c x) :
    Fintype.card (S → Fin 4) ≤ 16 * (univ.filter (fun c : S → Fin 4 =>
      ∀ i, (R.filter (fun p => extc c p = i)).card = 1)).card := by
  classical
  let lab : R ≃ Fin 4 := Fintype.equivOfCardEq (by simp [four])
  let D := S \ R
  let build (a : Equiv.Perm (Fin 4) × (D → Fin 4)) (x : S) : Fin 4 :=
    if h : x.val ∈ R then a.1 (lab ⟨x.val, h⟩)
    else a.2 ⟨x.val, mem_sdiff.mpr ⟨x.property, h⟩⟩
  have onRow (a) (x : R) :
      extc (build a) x = a.1 (lab x) := by
    rw [agree (build a) (⟨x.val, sub x.property⟩ : S)]
    simp [build, x.property]
  have count := card_le_card_of_injOn build (s := univ)
    (t := univ.filter (fun c : S → Fin 4 =>
      ∀ i, (R.filter (fun p => extc c p = i)).card = 1)) (by
      intro a _
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      let y := lab.symm (a.1.symm i)
      apply card_eq_one.mpr
      refine ⟨y.val, ?_⟩
      ext p
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hp, he⟩
        rw [onRow a (⟨p,hp⟩ : R)] at he
        have eqx : (⟨p,hp⟩ : R) = y := lab.injective (a.1.injective (by simpa [y] using he))
        exact congrArg Subtype.val eqx
      · rintro rfl
        exact ⟨y.property, by simp [onRow, y]⟩) (by
      intro a _ b _ eqn
      apply Prod.ext
      · apply Equiv.ext
        intro i
        let x := lab.symm i
        have h := congrFun eqn (⟨x.val, sub x.property⟩ : S)
        simpa [build, x.property, x] using h
      · funext x
        have hx := mem_sdiff.mp x.property
        have h := congrFun eqn (⟨x.val, hx.1⟩ : S)
        simpa [build, hx.2] using h)
  have sizes := card_sdiff_add_card_eq_card sub
  change D.card + R.card = S.card at sizes
  simp only [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_coe] at count ⊢
  rw [← sizes, four, pow_add]
  norm_num at count ⊢
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1.H1 := by
  classical
  intro P E _ F row four
  let S := F.biUnion row
  let extc (c : S → Fin 4) (p : P) := if h : p ∈ S then c ⟨p,h⟩ else 0
  let good (c : S → Fin 4) (e : E) := ∀ i, ((row e).filter (fun p => extc c p = i)).card = 1
  have hrow (e) (he : e ∈ F) := row_count S (row e)
    (fun _ hp => mem_biUnion.mpr ⟨e, he, hp⟩) (four e he) extc (by simp [extc])
  have total : (∑ _c : S → Fin 4, F.card) ≤
      ∑ c : S → Fin 4, 16 * (F.filter (good c)).card := by
    calc
      _ = ∑ _e ∈ F, Fintype.card (S → Fin 4) := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ F, 16 * (univ.filter (fun c => good c e)).card :=
        sum_le_sum hrow
      _ = _ := by
        simp only [card_filter, mul_sum]
        rw [sum_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨extc c, F.filter (good c), filter_subset _ _, hc, fun _ he => (mem_filter.mp he).2⟩
