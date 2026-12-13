import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4

/-!
A finite window formulation of the sieve input. The primes in a block may
repeat a window arbitrarily often. Only the two extreme labels must differ
in increasing order. We use the local logarithm for each adjacent pair to
match the normalization in Erdos5. No pair of labels is prescribed.
-/

open Erdos5 Filter Real
open scoped Topology

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4_H1_R1

/-- Find a translated collection of four windows covering a whole block
of primes, with at least two occupied labels. The preceding and following primes
must lie outside the entire span of the four windows, so one cannot
simply select a convenient adjacent pair and ignore intervening windows. -/
def H1 : Prop := ∀ β : Fin 4 → ℝ, Monotone β →
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (a b : ℕ) (x : ℝ) (c : ℕ → Fin 4), N ≤ a ∧ 2 ≤ a ∧ a < b ∧ c a < c b ∧
      ((Nat.nth Nat.Prime (a - 1) : ℝ) - x) / log a < β 0 - ε ∧
      β 3 + ε < ((Nat.nth Nat.Prime (b + 1) : ℝ) - x) / log a ∧
      ∀ k : ℕ, a ≤ k → k < b →
        ∀ t : ℕ, k ≤ t → t ≤ k + 1 →
          |((Nat.nth Nat.Prime t : ℝ) - x) / log k - β (c t)| < ε

/-- A sequence approximating a moving target from a finite family
at unboundedly late indices has a cluster point in that family. -/
def H2 : Prop := ∀ (f : ℕ → ℝ) (d : Fin 4 → Fin 4 → ℝ),
    (∀ m : ℕ, ∃ (k : ℕ) (i j : Fin 4), m ≤ k ∧ i < j ∧
      |f k - d i j| < 1 / ((m : ℝ) + 1)) →
    ∃ i j : Fin 4, i < j ∧ MapClusterPt (d i j) atTop f

theorem extraction : H2 := by
  intro f d h
  choose k i j hk hij he using h
  have hf : ∃ᶠ m in atTop, ∃ u v : Fin 4, i m = u ∧ j m = v :=
    Frequently.of_forall fun m => ⟨_, _, rfl, rfl⟩
  obtain ⟨u, hu⟩ := frequently_exists.mp hf
  obtain ⟨v, hv⟩ := frequently_exists.mp hu
  obtain ⟨m, hm, hn⟩ := hv.exists
  refine ⟨u, v, hm ▸ hn ▸ hij m, mapClusterPt_iff_frequently.mpr ?_⟩
  intro s hs
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine frequently_atTop.2 fun N => ?_
  have ht : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)
  obtain ⟨n, ⟨rfl, rfl⟩, hN, hδ⟩ := (hv.and_eventually ((eventually_ge_atTop N).and ht)).exists
  exact ⟨k n, hN.trans (hk n), hsub (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (he n).trans hδ)⟩

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4.H1 := by
  intro windows extract β hβ
  apply extract normalizedGap (fun i j => β j - β i)
  intro m
  let r : ℝ := 1 / ((m : ℝ) + 1)
  obtain ⟨a, b, x, c, ha, _, hab, hc, _, _, hw⟩ := windows β hβ (r / 2)
    (by unfold r; positivity) m
  have step : ∃ k : ℕ, a ≤ k ∧ k < b ∧ c k < c (k + 1) := by
    by_contra! h
    have aux : ∀ n : ℕ, a ≤ n → n ≤ b → c n ≤ c a := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n hn ih =>
        intro hnb
        exact (h n hn hnb).trans (ih (by omega))
    exact hc.not_ge (aux b hab.le le_rfl)
  obtain ⟨k, hak, hkb, hlt⟩ := step
  refine ⟨k, c k, c (k+1), ha.trans hak, hlt, ?_⟩
  have h₀ := abs_lt.mp (hw k hak hkb k le_rfl (by omega))
  have h₁ := abs_lt.mp (hw k hak hkb (k+1) (by omega) le_rfl)
  have hp : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (k+1) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  change |normalizedGap k - (β (c (k+1)) - β (c k))| < r
  rw [normalizedGap, primeGap, Nat.cast_sub hp, sub_div]
  simp only [sub_div] at h₀ h₁
  apply abs_lt.mpr
  constructor <;> linarith

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4_H1_R1
