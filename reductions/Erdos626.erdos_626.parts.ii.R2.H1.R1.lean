import OMAReductions.R_Erdos626_erdos_626_parts_ii_R2

/-! Separate the odd case into the known upper estimate and the sharp construction
predicted by Erdős. Both statements concern individual graphs. The construction
would also determine the value of the exponent, beyond mere convergence. -/

namespace OMA.R_Erdos626_erdos_626_parts_ii_R2_H1_R1

open Filter
open scoped Topology

/-- Universal coloring bound for graphs of girth exceeding an odd threshold. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth →
      ∀ c : ℕ, G.chromaticNumber = c → (c : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε)

/-- Construct graphs requiring nearly the predicted number of colors. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∃ c : ℕ, G.chromaticNumber = c ∧ (n : ℝ) ^ (2 / ((m : ℝ) + 1) - ε) ≤ (c : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_parts_ii_R2.H1 := by
  intro upper lower m hm
  by_cases small : m ≤ 2
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hp : 1 < (n : ℝ) := by exact_mod_cast hn
    simp [Erdos626.h_of_le_two m n small, (Real.log_pos hp).ne']
  have big : 3 ≤ m := by omega
  let a : ℝ := 2 / ((m : ℝ) + 1)
  refine ⟨a, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℕ), upper m hm big (ε / 2) (half_pos hε),
    lower m hm big (ε / 2) (half_pos hε)] with n hn hu hl
  obtain ⟨G, hg, c, hc, hlow⟩ := hl
  let S := {k : ℕ | ∃ F : SimpleGraph (Fin n), (m : ℕ∞) < F.egirth ∧ F.chromaticNumber = k}
  have mem : c ∈ S := ⟨G, hg, hc⟩
  have bd : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro k ⟨F, _, hk⟩
    have h := F.chromaticNumber_le_card
    rw [hk, Fintype.card_fin] at h
    exact_mod_cast h
  have topmem : Erdos626.h m n ∈ S := Nat.sSup_mem ⟨c, mem⟩ bd
  obtain ⟨F, hf, he⟩ := topmem
  have hi : (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (a + ε / 2) := hu F hf _ he
  have lo : (n : ℝ) ^ (a - ε / 2) ≤ (Erdos626.h m n : ℝ) :=
    hlow.trans (Nat.cast_le.mpr (le_csSup bd mem))
  have hp : 1 < (n : ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans hp
  have l := Real.log_le_log (Real.rpow_pos_of_pos pos _) lo
  have u := Real.log_le_log ((Real.rpow_pos_of_pos pos _).trans_le lo) hi
  rw [Real.log_rpow pos] at l u
  have l' := (le_div_iff₀ (Real.log_pos hp)).mpr l
  have u' := (div_le_iff₀ (Real.log_pos hp)).mpr u
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos626_erdos_626_parts_ii_R2_H1_R1
