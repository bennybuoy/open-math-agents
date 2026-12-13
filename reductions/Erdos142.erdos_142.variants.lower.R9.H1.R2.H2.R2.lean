import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R2

open Erdos142 Filter


/-- The ambient interval bounds the cardinality of every admissible set. -/
def H1 : Prop :=
  ∀ k j : ℕ, 3 ≤ k → r k (2 ^ j) ≤ 2 ^ j

/-- Above the threshold a/j, find a scale between the square root of the
original length and the original length with four times the density. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℝ, 0 < a → ∀ᶠ j : ℕ in atTop,
    a < (j : ℝ) * ((r k (2 ^ j) : ℝ) / 2 ^ j) →
      ∃ m : ℕ, m < j ∧ j ≤ 2 * m ∧ 4 * ((r k (2 ^ j) : ℝ) / 2 ^ j) ≤ ((r k (2 ^ m) : ℝ) / 2 ^ m)

/-- First bound the weighted densities globally by descending to the finite
initial segment. Then halve that bound on successive tails until it reaches a. -/
lemma iterate_bound (w : ℕ → ℝ) (hw : ∀ j : ℕ, w j ≤ j)
    (a : ℝ) (ha : 0 < a) (J : ℕ)
    (step : ∀ j ≥ J, a < w j → ∃ m : ℕ, m < j ∧ j ≤ 2 * m ∧ 2 * w j ≤ w m) :
    ∀ᶠ j : ℕ in atTop, w j ≤ a := by
  let C : ℝ := max a J
  have base (j : ℕ) : w j ≤ C := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : J ≤ j
      · by_cases h : a < w j
        · obtain ⟨m, hm, _, hinc⟩ := step j hj h
          linarith [ih m hm]
        · exact (le_of_not_gt h).trans (le_max_left _ _)
      · exact (hw j).trans ((Nat.cast_le.mpr (le_of_not_ge hj)).trans (le_max_right _ _))
  have tail (n : ℕ) : ∀ᶠ j : ℕ in atTop, w j ≤ max a (C / 2 ^ n) := by
    induction n with
    | zero =>
      filter_upwards with j
      simpa using (base j).trans (le_max_right a C)
    | succ n ih =>
      obtain ⟨L, hL⟩ := eventually_atTop.mp ih
      filter_upwards [eventually_ge_atTop J, eventually_ge_atTop (2 * L)] with j hj hl
      by_cases h : a < w j
      · obtain ⟨m, _, hm, hinc⟩ := step j hj h
        have hb := hL m (by omega)
        rcases le_max_iff.mp hb with hb | hb
        · linarith
        · apply le_max_of_le_right
          rw [pow_succ, ← div_div]
          linarith
      · exact (le_of_not_gt h).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / a) (by norm_num : (1 : ℝ) < 2)
  have hc : C / 2 ^ n ≤ a := (div_le_iff₀ (by positivity)).mpr (by
    linarith [(div_lt_iff₀ ha).mp hn])
  simpa only [max_eq_left hc] using tail n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2.H2 := by
  intro hcard hinc k hk ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hinc k hk ε hε)
  let density (k j : ℕ) : ℝ := (r k (2 ^ j) : ℝ) / 2 ^ j
  let w (j : ℕ) := (j : ℝ) * density k j
  have hw (j : ℕ) : w j ≤ j := by
    have hd : density k j ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
      rw [one_mul]
      exact_mod_cast hcard k j hk
    exact mul_le_of_le_one_right (by positivity) hd
  have step (j : ℕ) (hj : J ≤ j) (h : ε < w j) :
      ∃ m : ℕ, m < j ∧ j ≤ 2 * m ∧ 2 * w j ≤ w m := by
    obtain ⟨m, hm, hsize, hd⟩ := hJ j hj h
    refine ⟨m, hm, hsize, ?_⟩
    have hs : (j : ℝ) ≤ 2 * m := by exact_mod_cast hsize
    have hp : 0 ≤ density k j := by unfold density; positivity
    dsimp [w]
    linarith [mul_le_mul_of_nonneg_right hs hp,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) m)]
  filter_upwards [iterate_bound w hw ε hε J step, eventually_gt_atTop (0 : ℕ)] with j hj hp
  change density k j - density k (2 * j) ≤ ε / j
  apply le_trans (sub_le_self _ (show 0 ≤ density k (2 * j) by unfold density; positivity))
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < j)).mpr (by rw [mul_comm]; exact hj)

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R2
