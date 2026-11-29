import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! The increments of the cubed logarithm telescope on an interval.
Translate averaging therefore turns a uniform bound on their mass over
progression-free sets into an extremal density bound of order log⁻³ N.
The eventual threshold absorbs the length-dependent constant. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1

open Erdos142 Filter Real Finset

/-- A uniform weighted mass bound on finite progression-free sets. On a dyadic
block starting at 2^j the increment of the cubed logarithm is O((1+j)^2/2^j).
Thus the dyadic weighted summation estimate in Quasipolynomial Bounds for
Arithmetic Progressions, section 11, applies. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∃ C : ℝ, 0 < C ∧
    ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ B, (log ((n : ℝ) + 1) ^ 3 - log (n : ℝ) ^ 3) ≤ C

/-- Weighted averaging over integer translates. Intersect the translates of A
with the interval. Each point occurs in exactly card A intersections, each
intersection is progression-free, and at most 2N shifts need be considered. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
      ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
        (A.card : ℝ) * (∑ n ∈ Icc 1 N, w n) ≤ 2 * (N : ℝ) * ∑ n ∈ B, w n

lemma log_weight_nonneg (n : ℕ) :
    0 ≤ log ((n : ℝ) + 1) ^ 3 - log (n : ℝ) ^ 3 := by
  cases n with
  | zero => simp
  | succ n =>
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ (log_nonneg (by exact_mod_cast Nat.succ_pos n))
    exact log_le_log (by positivity) (by linarith)

lemma log_weight_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (log ((n : ℝ) + 1) ^ 3 - log (n : ℝ) ^ 3)) =
      log ((N : ℝ) + 1) ^ 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    ring

lemma extremizer (k N : ℕ) (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = r k N := by
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  have hne : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast hk) (he ▸ hAP)).elim
  obtain ⟨A, hA, hfree, hcard⟩ := Nat.sSup_mem hne hb
  exact ⟨A, hA, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H2 := by
  intro hmass havg
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  obtain ⟨C, hC, hbound⟩ := hmass k hk hres
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually_ge_atTop (2 * C)]
    with N hN hlarge
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer k N (by omega)
  obtain ⟨B, _, hB, hav⟩ := havg k N A (by omega) hA hfree _ log_weight_nonneg
  rw [log_weight_sum, hcard] at hav
  have hpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hmono : log (N : ℝ) ^ 3 ≤ log ((N : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ hpos.le (log_le_log (by positivity) (by linarith)) _
  have hcube : (r k N : ℝ) * log (N : ℝ) ^ 3 ≤ (N : ℝ) * log (N : ℝ) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
    _ ≤ _ := hav
    _ ≤ 2 * (N : ℝ) * C := mul_le_mul_of_nonneg_left (hbound B hB) (by positivity)
    _ = (N : ℝ) * (2 * C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg _)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  apply le_of_mul_le_mul_right _ hpos
  simpa only [pow_succ, mul_assoc] using hcube

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1
