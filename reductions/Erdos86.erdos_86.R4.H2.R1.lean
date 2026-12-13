import OMAReductions.R_Erdos86_erdos_86_R4

/-! Restrict to a single test dimension, encoding each undirected edge
twice and forbidding the four occupied sides of a coordinate face. -/

namespace OMA.R_Erdos86_erdos_86_R4_H2_R1

open Filter SimpleGraph Finset
open scoped Classical

/-- Average over a uniform base vertex and a uniform injection of k
directions. Each directed test edge samples a uniform directed cube edge. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 0 < k → k ≤ n →
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n → ¬ cycleGraph 4 ⊑ H →
      ∃ a : (Fin k → Bool) → Fin k → Bool, ((∀ (x : Fin k → Bool) (i : Fin k), a x i = a (Function.update x i (!x i)) i) ∧
        ∀ (x : Fin k → Bool) (i j : Fin k), i ≠ j → a x i = true → a x j = true →
          a (Function.update x i (!x i)) j = true → a (Function.update x j (!x j)) i = false) ∧
        (H.edgeSet.ncard : ℝ) * (k * (2 : ℝ)^k) ≤
          (∑ x, ∑ i, if a x i then (1 : ℝ) else 0) * (n * (2 : ℝ)^(n - 1))

/-- For each tolerance it suffices to bound one finite Boolean optimization
problem. The dimension can depend on the tolerance. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧
    ∀ a : (Fin k → Bool) → Fin k → Bool, ((∀ (x : Fin k → Bool) (i : Fin k), a x i = a (Function.update x i (!x i)) i) ∧
        ∀ (x : Fin k → Bool) (i j : Fin k), i ≠ j → a x i = true → a x j = true →
          a (Function.update x i (!x i)) j = true → a (Function.update x j (!x j)) i = false) →
      (∑ x, ∑ i, if a x i then (1 : ℝ) else 0) ≤ (1 / 2 + δ) * (k * (2 : ℝ)^k)

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R4.H2 := by
  intro sample bound ε hε
  obtain ⟨k, hk, test⟩ := bound (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop k] with n hn
  intro H sub
  dsimp only
  intro dense _
  by_contra free
  obtain ⟨a, ha, lower⟩ := sample k n hk hn H sub free
  have hn' : 0 < n := lt_of_lt_of_le hk hn
  have upper := mul_le_mul_of_nonneg_right (test a ha)
    (show 0 ≤ (n : ℝ) * 2^(n - 1) by positivity)
  apply (not_lt_of_ge (lower.trans upper))
  calc
    _ = (1 / 2 + ε / 2) * n * 2^(n - 1) * (k * (2 : ℝ)^k) := by ring
    _ < (1 / 2 + ε) * n * 2^(n - 1) * (k * (2 : ℝ)^k) := by
      gcongr
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right dense (by positivity)

end OMA.R_Erdos86_erdos_86_R4_H2_R1
