import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat

/-! Finiteness of exponents by coordinatewise comparison of equal-length products. -/

private lemma finiteRatios (C D k : ℕ) (hC : 0 < C) (hD : 0 < D) :
    {a : ℕ | ∃ v : Fin k → ℕ,
      (∏ i, ((v i : ℚ) / (v i + 1))) =
        (C : ℚ) / D * (1 + 1 / (2 : ℚ)^a)}.Finite := by
  classical
  by_contra hinf
  let s := {a : ℕ | ∃ v : Fin k → ℕ,
      (∏ i, ((v i : ℚ) / (v i + 1))) =
        (C : ℚ) / D * (1 + 1 / (2 : ℚ)^a)}
  have : Infinite s := Set.Infinite.to_subtype hinf
  let e := Nat.Subtype.orderIsoOfNat s
  choose v hv using fun n : ℕ => (e n).property
  obtain ⟨m,n,hmn,hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ i, ((v m i : ℚ) / (v m i + 1))) ≤
      ∏ i, ((v n i : ℚ) / (v n i + 1)) := by
    apply Finset.prod_le_prod
    · intros
      positivity
    · intro i _
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have h : (v m i : ℚ) ≤ v n i := by exact_mod_cast hle i
      nlinarith
  rw [hv m, hv n] at hprod
  have hexp : (e m : ℕ) < e n := e.strictMono hmn
  have hp : (2 : ℚ)^(e m : ℕ) < 2^(e n : ℕ) := pow_lt_pow_right₀ (by norm_num) hexp
  exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_left
    (add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) hp) 1) (by positivity))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H3 := by
  classical
  intro C D B hC hD
  apply (Set.Finite.biUnion (Finset.range (B+1)).finite_toSet
    (fun k _ => finiteRatios C D k hC hD)).subset
  rintro a ⟨P, _, hcard, heq⟩
  refine Set.mem_iUnion₂.mpr ⟨P.card, Finset.mem_range.mpr (by omega), ?_⟩
  let e : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).val, ?_⟩
  rw [e.prod_comp (fun p : P => ((p.val : ℚ) / (p.val + 1))),
    (Finset.prod_coe_sort P (fun p : ℕ => (p : ℚ) / (p + 1))), Finset.prod_div_distrib]
  have h : (C : ℚ) * (2^a+1) * (∏ p ∈ P, ((p : ℚ)+1)) =
      2^a * D * ∏ p ∈ P, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_prod, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) heq
  have hn : 0 < ∏ p ∈ P, ((p : ℚ)+1) := Finset.prod_pos fun _ _ => by positivity
  field_simp
  linarith only [h]
