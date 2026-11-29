import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3

/-! Transfer a dyadic interval estimate to an arbitrary odd cycle by averaging
over translates of the largest dyadic window that fits inside it. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1

open Filter

/-- Dyadic interval specialization of Theorem 1.1 of
Quasipolynomial Bounds for Arithmetic Progressions (OpenAI, 2026).
Shrinking the positive exponent absorbs its multiplicative constants. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.range (2 ^ j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-(((j + 1 : ℕ) : ℝ) ^ ε))

/-- Averaging all translates of a length-L interval in the cycle gives a window
of at least the ambient density. A positive step of an integer progression
in this window is smaller than the modulus, so it survives reduction. -/
def H2 : Prop :=
  ∀ k m L : ℕ, 2 ≤ k → 0 < L → L ≤ m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    ∃ S : Finset ℕ, S ⊆ Finset.range L ∧ E.card * L ≤ S.card * m ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

private lemma loglog_le_dyadic {m : ℕ} (hm : 1 ≤ Real.log (m : ℝ)) :
    Real.log (Real.log (m : ℝ)) ≤ Real.log ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
  have hpos : 0 < (m : ℝ) := by
    by_contra! h
    have : m = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg m)
    norm_num [this] at hm
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  apply Real.log_le_log (by linarith)
  calc
    Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 m + 1)) := Real.log_le_log hpos hpow
    _ = ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3.H2 := by
  intro hdyad hwindow k hk
  obtain ⟨ε, hε, hd⟩ := hdyad k hk
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  let m (N : ℕ) := 2 * N + 1
  let j (N : ℕ) := Nat.log 2 (m N)
  have hmt : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with N hN
    dsimp [m]
    omega
  have hjt : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hmt.eventually_ge_atTop (2 ^ b)] with N hN
    exact Nat.le_log_of_pow_le (by decide) hN
  have hxt : Tendsto (fun N => ((j N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hjt)
  have hg := (isLittleO_log_rpow_rpow_atTop 2 hε).bound (by norm_num : (0 : ℝ) < 1)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hmt)).eventually_ge_atTop 1
  filter_upwards [hjt.eventually hd, hxt.eventually hg, hlog] with N hdy hgrowth hm
  intro E hE
  have hL : 2 ^ j N ≤ m N := Nat.pow_log_le_self 2 (by dsimp [m]; omega)
  obtain ⟨S, hS, hcard, hfree⟩ := hwindow k (m N) (2 ^ j N) (by omega) (by positivity) hL E hE
  have hSbound := hdy S hS hfree
  have hreal : (E.card : ℝ) * (2 : ℝ) ^ j N ≤ (S.card : ℝ) * (m N : ℝ) := by
    exact_mod_cast hcard
  have hpow : Real.log (Real.log (m N : ℝ)) ^ (2 : ℝ) ≤ ((j N + 1 : ℕ) : ℝ) ^ ε := by
    have hbase := loglog_le_dyadic hm
    have hleft := Real.rpow_le_rpow (Real.log_nonneg hm) hbase (by norm_num : (0 : ℝ) ≤ 2)
    apply hleft.trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ ((j N + 1 : ℕ) : ℝ)) ε),
      Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log ((j N + 1 : ℕ) : ℝ)))] using hgrowth
  change (E.card : ℝ) ≤ (m N : ℝ) * Real.exp (-1 * Real.log (Real.log (m N : ℝ)) ^ (2 : ℝ))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2 : ℝ) ^ j N)).mp
  calc
    (E.card : ℝ) * (2 : ℝ) ^ j N ≤ (S.card : ℝ) * (m N : ℝ) := hreal
    _ ≤ ((2 : ℝ) ^ j N * Real.exp (-(((j N + 1 : ℕ) : ℝ) ^ ε))) * (m N : ℝ) :=
      mul_le_mul_of_nonneg_right hSbound (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ j N * Real.exp (-1 * Real.log (Real.log (m N : ℝ)) ^ (2 : ℝ))) * (m N : ℝ) := by
      gcongr
      linarith
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1
