import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1_H2_R1

open Erdos769

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R1_H2_R1.H3 := by
  classical
  rintro n _ k ⟨t, ht, cover⟩
  obtain ⟨i, _, _⟩ := cover (fun _ => 0) (fun _ => ⟨le_rfl, zero_lt_one⟩)
  let Q := t i
  obtain ⟨hp, hb⟩ : Q.InsideUnit := ht i
  let sub : (Fin n → Bool) → Cube n := fun b =>
    ⟨fun j => if b j then Q.lower j + Q.side / 2 else Q.lower j, Q.side / 2⟩
  let bits : (Fin n → ℝ) → Fin n → Bool := fun x j =>
    decide (Q.lower j + Q.side / 2 ≤ x j)
  have mem (b : Fin n → Bool) (x : Fin n → ℝ) :
      (sub b).Mem x ↔ Q.Mem x ∧ b = bits x := by
    constructor
    · intro h
      constructor
      · intro j
        have hj := h j
        simp only [sub] at hj
        split at hj <;> constructor <;> linarith
      · funext j
        have hj := h j
        cases e : b j <;> simp [sub, e] at hj <;> simp [bits] <;> linarith
    · rintro ⟨hx, rfl⟩ j
      have hj := hx j
      simp only [sub, bits, decide_eq_true_eq]
      split <;> constructor <;> linarith
  let I := {a : Fin k // a ≠ i} ⊕ (Fin n → Bool)
  let u : I → Cube n := Sum.elim (fun a => t a.val) sub
  have inside (a : I) : (u a).InsideUnit := by
    cases a with
    | inl a => exact ht a.val
    | inr b =>
      change (sub b).InsideUnit
      refine ⟨half_pos hp, fun j => ?_⟩
      have hj := hb j
      simp only [sub]
      split <;> constructor <;> linarith
  have unique (x : Fin n → ℝ) (hx : InUnit x) : ∃! a : I, (u a).Mem x := by
    obtain ⟨a, ha, hu⟩ := cover x hx
    by_cases e : a = i
    · subst a
      refine ⟨Sum.inr (bits x), (mem _ _).2 ⟨ha, rfl⟩, ?_⟩
      rintro (c | b) h
      · exact (c.property (hu c.val h)).elim
      · exact congrArg Sum.inr ((mem b x).1 h).2
    · refine ⟨Sum.inl ⟨a, e⟩, ha, ?_⟩
      rintro (c | b) h
      · exact congrArg Sum.inl (Subtype.ext (hu c.val h))
      · exact (e (hu i ((mem b x).1 h).1).symm).elim
  have card : Fintype.card I = k + (2^n - 1) := by
    have hk := i.isLt
    have hpow : 0 < (2 : ℕ)^n := by positivity
    have hc : Fintype.card {a : Fin k // a ≠ i} = k - 1 := by
      simpa using Fintype.card_subtype_compl (fun a : Fin k => a = i)
    simp only [I, Fintype.card_sum, hc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  let E := Fintype.equivFinOfCardEq card
  refine ⟨fun j => u (E.symm j), fun j => inside _, fun x hx => ?_⟩
  obtain ⟨a, ha, hu⟩ := unique x hx
  refine ⟨E a, by simpa using ha, fun j hj => E.symm.injective ?_⟩
  rw [E.symm_apply_apply]
  exact hu _ hj
