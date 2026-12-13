import OMAReductions.R_Erdos78_erdos_78_R3_H1_R1

open Filter Real Module

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R3_H1_R1.H2 := by
  classical
  refine ⟨144, by norm_num, ?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hl, eventually_ge_atTop 2] with N l hn
  let m := 4 * (Nat.log 2 N + 1)
  let V := Fin m → ZMod 2
  let E := V →ₗ[ZMod 2] V
  letI : Finite E := Finite.of_injective (fun f : E => (f : V → V)) (by intro f g h; exact LinearMap.ext (congrFun h))
  letI : Fintype E := Fintype.ofFinite E
  -- Every subspace is the range of a projection along a complement.
  let T := Finset.univ.image (fun f : E => LinearMap.range f)
  let S := T.filter (fun U : Submodule (ZMod 2) V => finrank (ZMod 2) U ≤ (m + 1) / 2)
  refine ⟨m, rfl, S, ?_, ?_⟩
  · intro U
    obtain ⟨W, hW⟩ := U.exists_isCompl
    have hu : U ∈ T := Finset.mem_image.mpr
      ⟨U.projection W hW, Finset.mem_univ _, Submodule.range_projection hW⟩
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hu, h⟩⟩
  have hc : S.card ≤ 2 ^ (m * m) := by
    calc
      S.card ≤ T.card := Finset.card_filter_le _ _
      _ ≤ Fintype.card E := Finset.card_image_le.trans_eq Finset.card_univ
      _ = _ := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
        simp [E, V, Module.finrank_linearMap]
  have hp : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have hm : (m : ℝ) ≤ 12 * log N := by
    unfold m
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  calc
    (S.card : ℝ) ≤ (2 : ℝ) ^ (m * m) := by exact_mod_cast hc
    _ = exp (((m * m : ℕ) : ℝ) * log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ exp (144 * log N ^ 2) := by
      rw [Real.exp_le_exp, Nat.cast_mul]
      have hs := pow_le_pow_left₀ (by positivity) hm 2
      nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ (m : ℝ) * m by positivity)]
