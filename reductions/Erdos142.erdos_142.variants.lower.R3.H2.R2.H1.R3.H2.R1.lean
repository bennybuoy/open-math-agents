import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3

/-!
Write N = 2^m. For the covering estimate, a shift sampled uniformly from
1 through 2N covers any fixed point with probability |S|/(2N). Taking
the ceiling of (2N/|S|) log(2N) independent shifts leaves fewer than one
uncovered point in expectation. Colour each point by a shift covering it.

A monochromatic progression then lies in a single translate of S. When S
is progression-free, the Ramsey estimate forces at least exp((log m)^2)
colours. The covering estimate bounds |S| times this number by 4(m+1)N,
and absorbing 4(m+1) gives the claimed decay with A = 2 and c = 1/2.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (exists_maximizer apFree_iff)

/-- Cover a dyadic interval by translates of any nonempty subset S.
The shift equation uses natural numbers on both sides. Sampling shifts
from twice the interval gives the factor proportional to its logarithm. -/
def H1 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 ^ m) → S.Nonempty →
    ∃ (q : ℕ) (color : ℕ → Fin q) (shift : Fin q → ℕ),
      q * S.card ≤ 4 * (m + 1) * 2 ^ m ∧
      ∀ x ∈ Finset.Icc 1 (2 ^ m), ∃ y ∈ S, x + shift (color x) = y + 2 ^ m

/-- A many-colour van der Waerden bound for progressions of length four. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, (q : ℝ) < Real.exp (Real.log (m : ℝ) ^ 2) →
    ∀ color : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 3 * d ≤ 2 ^ m ∧
      ∀ i < 4, color (a + i * d) = color a

lemma cover_cost (x : ℝ) (hx : 8 ≤ x) (hlog : 4 ≤ Real.log x) :
    4 * (x + 1) ≤ Real.exp (Real.log x ^ 2 / 2) := by
  have hxpos : 0 < x := by linarith
  calc
    4 * (x + 1) ≤ x * x := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hxpos.le]
    _ = Real.exp (Real.log x + Real.log x) := by rw [Real.exp_add, Real.exp_log hxpos]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ Real.log x by linarith)])

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3.H2 := by
  intro cover ramsey
  refine ⟨2, 1 / 2, by norm_num, by norm_num, ?_⟩
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ramsey, eventually_ge_atTop 8, ht.eventually_ge_atTop 4] with m hRam hm hlog
  rw [Real.rpow_two]
  obtain ⟨S, hsub, hfree, hcard⟩ := exists_maximizer (by decide : 1 < 4) (2 ^ m)
  rw [hcard]
  by_cases hS : S.Nonempty
  · obtain ⟨q, color, shift, hcost, hcover⟩ := cover m S hsub hS
    have hq : Real.exp (Real.log (m : ℝ) ^ 2) ≤ q := by
      by_contra! hsmall
      obtain ⟨a, d, ha, hd, hend, hmono⟩ := hRam q hsmall color
      obtain ⟨b, hb, heq⟩ := hcover a (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
      apply (apFree_iff (by decide : 1 < 4)).mp hfree
      refine ⟨b, d, hd, ?_⟩
      intro i hi
      have hle : i * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
      obtain ⟨y, hy, hyEq⟩ := hcover (a + i * d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hmono i hi] at hyEq
      have : b + i * d = y := by omega
      simpa [this] using hy
    have hcost' : (q : ℝ) * S.card ≤ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
      exact_mod_cast hcost
    apply le_of_mul_le_mul_right (a := Real.exp (Real.log (m : ℝ) ^ 2)) _ (Real.exp_pos _)
    calc
      (S.card : ℝ) * Real.exp (Real.log (m : ℝ) ^ 2) ≤ q * (S.card : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ _ := hcost'
      _ ≤ Real.exp (Real.log (m : ℝ) ^ 2 / 2) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (cover_cost m (by exact_mod_cast hm) hlog) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        rw [show -(1 / 2 : ℝ) * Real.log (m : ℝ) ^ 2 + Real.log (m : ℝ) ^ 2 =
          Real.log (m : ℝ) ^ 2 / 2 by ring]
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R1
