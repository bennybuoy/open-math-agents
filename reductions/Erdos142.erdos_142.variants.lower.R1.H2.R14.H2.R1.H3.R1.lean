import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1

open Filter

/-- A cyclic density estimate at dyadic scales, with a factor four of slack
for restricting representatives to the first quarter of the circle. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ᶠ j : ℕ in atTop,
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((2 : ℝ) ^ (m * j)) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.range (4 * N) →
        4 * N < 4 * (2 ^ ((m + 1) * j) * A.card) →
        ∃ a d : ℕ, 0 < d ∧ d < 4 * N ∧
          ∀ t < k, (a + t * d) % (4 * N) ∈ A

/-- In a quarter interval the signed differences of successive representatives
all agree. Reversing a decreasing progression gives a positive step. -/
def H2 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (∃ a d : ℕ, 0 < d ∧ d < 4 * N ∧
      ∀ t < k, (a + t * d) % (4 * N) ∈ S) →
    ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1.H3 := by
  intro hCyclic hLift k hk
  obtain ⟨m, hm, hev⟩ := hCyclic k hk
  refine ⟨m, hm, hev.mono ?_⟩
  intro j hj
  obtain ⟨N, hN, hsize, hcircle⟩ := hj
  refine ⟨N, hN, hsize, ?_⟩
  intro S hS hfree
  by_contra! hdense
  apply hfree
  apply hLift k N (by omega) hN S hS
  apply hcircle S ?_ (by omega)
  intro x hx
  have hxN := (Finset.mem_Icc.mp (hS hx)).2
  exact Finset.mem_range.mpr (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1
