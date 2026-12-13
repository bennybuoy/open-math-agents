import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R1

/-!
The prime number theorem and the elementary upper bound on the binomial
coefficient give H1. H2 asks for a positive proportion of logarithmic
mass in the rough part, allowing prime powers. Its cutoff is independent
of the proportion saved.
-/

namespace OMA.R_Erdos457_erdos_457_variants_one_sub_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in atTop,
    let k := ⌊Real.log n⌋₊
    let B := ⌈(1 - δ) * Real.log n ^ 2⌉₊
    let P := ∏ p ∈ (range B).filter (fun p => p.Prime ∧ k < p), p
    Real.log ((n + k).choose k) ≤ Real.log P + 2 * δ * Real.log n ^ 2

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    let k := ⌊Real.log n⌋₊
    ∃ d : ℕ, d ∣ (n + k).choose k ∧
      (∀ p : ℕ, p.Prime → p ∣ d → Real.log n ^ 2 ≤ p) ∧
      c * Real.log n ^ 2 < Real.log d

section Proof

theorem main : H1 → H2 → OMA.R_Erdos457_erdos_457_variants_one_sub_R1.H2 := by
  intro size rough
  obtain ⟨c, hc, hr⟩ := rough
  let δ := min (c / 2) (1 / 2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdc : 2 * δ ≤ c := by linarith [show δ ≤ c / 2 from min_le_left _ _]
  refine ⟨δ, hd, ?_⟩
  filter_upwards [size δ hd hd1, hr] with n hs hn
  let k := ⌊Real.log n⌋₊
  let B := ⌈(1 - δ) * Real.log n ^ 2⌉₊
  let S := (range B).filter (fun p => p.Prime ∧ k < p)
  let P := ∏ p ∈ S, p
  let C := (n + k).choose k
  obtain ⟨d, hdC, hprime, hlarge⟩ := hn
  change Real.log C ≤ Real.log P + 2 * δ * Real.log n ^ 2 at hs
  change ¬ P ∣ C
  intro hPC
  have hcop : P.Coprime d := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hb, hpr, _⟩ := mem_filter.mp hp
    apply hpr.coprime_iff_not_dvd.mpr
    intro hpd
    have hlt : (p : ℝ) < (1 - δ) * Real.log n ^ 2 :=
      Nat.lt_ceil.mp (mem_range.mp hb)
    exact (hprime p hpr hpd).not_gt (hlt.trans_le
      (mul_le_of_le_one_left (sq_nonneg _) (by linarith)))
  have hC : 0 < C := Nat.choose_pos (Nat.le_add_left k n)
  have hP := Nat.pos_of_dvd_of_pos hPC hC
  have hdpos := Nat.pos_of_dvd_of_pos hdC hC
  have hle : P * d ≤ C := Nat.le_of_dvd hC (hcop.mul_dvd_of_dvd_of_dvd hPC hdC)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ↑(P * d))
    (show (↑(P * d) : ℝ) ≤ C by exact_mod_cast hle)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hlog
  linarith [mul_le_mul_of_nonneg_right hdc (sq_nonneg (Real.log n))]

end Proof

end OMA.R_Erdos457_erdos_457_variants_one_sub_R1_H2_R1
