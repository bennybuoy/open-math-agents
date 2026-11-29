import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3

/-!
Cover the interval by translates of an extremal set and colour each point by
a translate containing it. A monochromatic progression then translates back
to the extremal set. The logarithmic cost of the cover is absorbed by the
quasipolynomial van der Waerden bound.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1

open Erdos142 Filter Real Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The quasipolynomial van der Waerden bound, in dyadic coordinates.
See section 1.4 of Quasipolynomial Bounds for Arithmetic Progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ exp ((m : ℝ) ^ ε) → ∀ χ : ℕ → Fin q,
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Icc 1 (2 ^ m) ∧ χ (a + i * d) = χ a

/-- Cover the full interval by translates of any nonempty subset. Choose random
shifts among the differences from the interval: one shift covers each point
with probability at least card S / (2 * 2 ^ m). Assign a covering shift to
each point as its colour. The two offsets encode a signed shift. -/
def H2 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → S ⊆ Icc 1 (2 ^ m) → 0 < S.card →
    ∃ (q : ℕ) (χ : ℕ → Fin q) (u v : Fin q → ℕ),
      q * S.card ≤ 8 * m * 2 ^ m ∧
      ∀ x ∈ Icc 1 (2 ^ m), ∃ y ∈ S, x + u (χ x) = y + v (χ x)

lemma covering_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (8 * (m : ℝ)) * exp (log (m : ℝ) ^ 2) ≤ exp ((m : ℝ) ^ ε) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 hε).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4,
    eventually_ge_atTop 1] with m hm hlog hm1
  change 4 ≤ log (m : ℝ) at hlog
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log (m : ℝ))),
    abs_of_nonneg (Real.rpow_nonneg hmpos.le ε)] at hm
  have h8 : log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  calc
    (8 * (m : ℝ)) * exp (log (m : ℝ) ^ 2) =
        exp (log 8 + log (m : ℝ) + log (m : ℝ) ^ 2) := by
          rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 8), exp_log hmpos]
    _ ≤ exp ((m : ℝ) ^ ε) := by
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ log (m : ℝ) - 4 by linarith)
        (show 0 ≤ log (m : ℝ) by linarith)]

lemma pullback_progression {S : Finset ℕ} {k N q : ℕ} (hk : 0 < k)
    {χ : ℕ → Fin q} {u v : Fin q → ℕ}
    (hcover : ∀ x ∈ Icc 1 N, ∃ y ∈ S, x + u (χ x) = y + v (χ x))
    {a d : ℕ} (hd : 0 < d)
    (hmono : ∀ i < k, a + i * d ∈ Icc 1 N ∧ χ (a + i * d) = χ a) :
    ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S := by
  have ha : a ∈ Icc 1 N := by simpa using (hmono 0 hk).1
  obtain ⟨b, hb, hbase⟩ := hcover a ha
  refine ⟨b, d, hd, fun i hi ↦ ?_⟩
  obtain ⟨hx, hcolour⟩ := hmono i hi
  obtain ⟨y, hy, heq⟩ := hcover _ hx
  rw [hcolour] at heq
  rwa [show b + i * d = y by omega]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3.H2 := by
  intro hram hcover k hk
  obtain ⟨ε, hε, hmono⟩ := hram k hk
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  filter_upwards [hmono, covering_cost hε, eventually_ge_atTop 1] with m hramsey hcost hm
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) (2 ^ m)
  rw [hcard, Real.rpow_two, neg_one_mul, exp_neg, ← div_eq_mul_inv]
  let E := exp (log (m : ℝ) ^ 2)
  have hE : 0 < E := exp_pos _
  change (S.card : ℝ) ≤ (2 : ℝ) ^ m / E
  by_contra! hlarge
  have hdense := (div_lt_iff₀ hE).mp hlarge
  have hspos : 0 < S.card := by
    exact_mod_cast lt_trans (div_pos (by positivity : 0 < (2 : ℝ) ^ m) hE) hlarge
  obtain ⟨q, χ, u, v, hq, hcov⟩ := hcover m S hm hS hspos
  have hqreal : (q : ℝ) * S.card ≤ (8 * (m : ℝ)) * (2 : ℝ) ^ m := by exact_mod_cast hq
  have hscale : 0 < 8 * (m : ℝ) := by positivity
  have hqsmall : (q : ℝ) ≤ exp ((m : ℝ) ^ ε) := by
    apply le_trans _ hcost
    apply le_of_lt
    apply lt_of_mul_lt_mul_right (a := (S.card : ℝ)) _ (Nat.cast_nonneg _)
    calc
      (q : ℝ) * S.card ≤ _ := hqreal
      _ < (8 * (m : ℝ)) * ((S.card : ℝ) * E) := mul_lt_mul_of_pos_left hdense hscale
      _ = ((8 * (m : ℝ)) * E) * S.card := by ring
  obtain ⟨a, d, hd, hap⟩ := hramsey q hqsmall χ
  exact (apFree_iff (by omega : 1 < k)).mp hfree
    (pullback_progression (by omega : 0 < k) hcov hd hap)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1
