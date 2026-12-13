import OMAReductions.R_Erdos942_erdos_942_R2

/-!
The infimum of eventual upper exponents is positive by the quarter-power
lower bound. Every exponent strictly above it works eventually, while
every exponent strictly below it is exceeded infinitely often.
-/

namespace OMA.R_Erdos942_erdos_942_R2_H2_R1

open Erdos942 Filter

/-- A polylogarithmic upper bound with any fixed exponent. -/
def H1 : Prop :=
  ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ A

/-- A weak fixed-rate lower bound for the count between consecutive squares. -/
def H2 : Prop :=
  {n : ℕ | (erdos_942.h n : ℝ) > Real.log n ^ (1 / 4 : ℝ)}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos942_erdos_942_R2.H2 := by
  intro upper lower
  let S : Set ℝ := {a | ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ a}
  have ne : S.Nonempty := upper
  have large : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  have lb : (1 / 4 : ℝ) ∈ lowerBounds S := by
    intro a ha
    change ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ a at ha
    by_contra! h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.and large)
    obtain ⟨n, hn, hnN⟩ := Set.Infinite.exists_gt lower N
    obtain ⟨hu, hl⟩ := hN n hnN.le
    exact (not_lt_of_ge (hu.trans (Real.rpow_le_rpow_of_exponent_le hl.le h.le))) hn
  have bd : BddBelow S := ⟨_, lb⟩
  refine ⟨sInf S, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_csInf ne lb), ?_⟩
  intro k
  have he : 0 < 1 / ((k : ℝ) + 1) := by positivity
  constructor
  · obtain ⟨a, ha, hal⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) he)
    change ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ a at ha
    filter_upwards [ha, large] with n hn hl
    exact lt_of_le_of_lt hn (Real.rpow_lt_rpow_of_exponent_lt hl hal)
  · intro fin
    obtain ⟨N, hN⟩ := fin.bddAbove
    apply (sub_lt_self (sInf S) he).not_ge
    apply csInf_le bd
    change ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ (sInf S - 1 / ((k : ℝ) + 1))
    filter_upwards [eventually_gt_atTop N] with n hn
    exact le_of_not_gt fun h => hn.not_ge (hN h)

end OMA.R_Erdos942_erdos_942_R2_H2_R1
