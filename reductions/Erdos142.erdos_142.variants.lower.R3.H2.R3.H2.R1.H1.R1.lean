import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1

/-! Relate five-term progression-free density to the number of colors needed
to color an interval without monochromatic five-term progressions. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1

open Filter Real Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A five-term van der Waerden bound. The quasipolynomial upper bound on
the van der Waerden numbers in equation (1.3) of Quasipolynomial Bounds for
Arithmetic Progressions suffices for this range of color counts. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) < exp ((log (log (N : ℝ))) ^ 2) →
    ∀ χ : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < 5,
      a + i * d ∈ Finset.Icc 1 N ∧ χ (a + i * d) = χ a

/-- Cover an interval by translates of any nonempty subset, assigning a
covering translate to every point. Each point lies in exactly |S| of the
2N+1 shifts indexed from 0 to 2N, so independent shifts give this bound. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ (q : ℕ) (χ : ℕ → Fin q) (t : Fin q → ℕ),
      (q : ℝ) * S.card ≤ 8 * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + t (χ x) = y + N

lemma no_monochromatic_progression {N q : ℕ} {S : Finset ℕ} {χ : ℕ → Fin q}
    {t : Fin q → ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree 5)
    (hcover : ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + t (χ x) = y + N)
    (hmono : ∃ a d : ℕ, 0 < d ∧ ∀ i < 5,
      a + i * d ∈ Finset.Icc 1 N ∧ χ (a + i * d) = χ a) : False := by
  obtain ⟨a, d, hd, h⟩ := hmono
  have ha : a ∈ Finset.Icc 1 N := by simpa using (h 0 (by decide)).1
  obtain ⟨b, _, hb⟩ := hcover a ha
  apply (apFree_iff (by decide : 1 < 5)).mp hf
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hy, he⟩ := hcover _ (h i hi).1
  rw [(h i hi).2] at he
  have : b + i * d = y := by omega
  change b + i * d ∈ S
  rwa [this]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1.H1 := by
  intro hRamsey hCover
  refine ⟨2, 1 / 2, by norm_num, by norm_num, ?_⟩
  have hlog := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hll := tendsto_log_atTop.comp hlog
  filter_upwards [hRamsey, eventually_ge_atTop (2 : ℕ),
    hll.eventually_ge_atTop 8] with N hcolor hN hx
  let x := log (log (N : ℝ))
  change (8 : ℝ) ≤ x at hx
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogpos : 0 < log (N : ℝ) := log_pos (by linarith)
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (by decide : 1 < 5) N
  rw [he]
  by_cases hs : S.Nonempty
  · obtain ⟨q, χ, t, hbudget, hcover⟩ := hCover N hN S hS hs
    have hq : exp (x ^ 2) ≤ (q : ℝ) := by
      by_contra! hsmall
      exact no_monochromatic_progression hf hcover (hcolor q hsmall χ)
    have habsorb : 8 * log (N : ℝ) ≤ exp (x ^ 2 / 2) := by
      have h8 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
      have hle : log 8 + x ≤ x ^ 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x)]
      calc
        8 * log (N : ℝ) = exp (log 8 + x) := by
          rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 8), exp_log hlogpos]
        _ ≤ _ := exp_le_exp.mpr hle
    have hcard : (S.card : ℝ) * exp (x ^ 2) ≤ (N : ℝ) * exp (x ^ 2 / 2) := by
      calc
        _ ≤ (q : ℝ) * S.card := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hq (by positivity)
        _ ≤ _ := hbudget
        _ ≤ _ := by
          calc
            8 * (N : ℝ) * log N = N * (8 * log N) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left habsorb (by positivity)
    rw [Real.rpow_two]
    change (S.card : ℝ) ≤ (N : ℝ) * exp (-(1 / 2 : ℝ) * x ^ 2)
    refine le_of_mul_le_mul_right ?_ (exp_pos (x ^ 2))
    rw [mul_assoc, ← exp_add, show -(1 / 2 : ℝ) * x ^ 2 + x ^ 2 = x ^ 2 / 2 by ring]
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1
