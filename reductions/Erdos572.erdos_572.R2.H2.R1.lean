import OMAReductions.R_Erdos572_erdos_572_R2

namespace OMA.R_Erdos572_erdos_572_R2_H2_R1

open SimpleGraph

/-- At dyadic parameters q, construct dense graphs allowing O(edges) unlabelled
copies of the forbidden cycle. No cycle avoidance is required. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A B t : ℕ, 0 < A ∧ ∀ j : ℕ, t ≤ j →
    ∃ G : SimpleGraph (Fin ((2 ^ j) ^ k)),
      (2 ^ j) ^ (k + 1) ≤ A * G.edgeSet.ncard ∧
      G.copyCount (cycleGraph (2 * k)) ≤ B * G.edgeSet.ncard

/-- Alteration and padding. Sample each edge with probability 1/(2B+2).
Each cycle survives with probability at most the square of this probability.
Delete one edge per surviving cycle and add isolated vertices. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B m n : ℕ, m ≤ n → ∀ G : SimpleGraph (Fin m),
    G.copyCount (cycleGraph (2 * k)) ≤ B * G.edgeSet.ncard →
    G.edgeSet.ncard ≤ (4 * B + 4) * extremalNumber n (cycleGraph (2 * k))

theorem main : H1 → H2 → OMA.R_Erdos572_erdos_572_R2.H2 := by
  intro build alter k hk
  obtain ⟨A, B, t, hA, family⟩ := build k hk
  have hb : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) (by omega)
  refine ⟨2 ^ (k + 1) * (A * (4 * B + 4)), (2 ^ k) ^ t, by positivity, ?_⟩
  intro n hn
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near
    (show 1 ≤ n from le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hn) hb
  have ht : t ≤ j := by
    by_contra! h
    exact (not_le_of_gt hi) ((pow_le_pow_right₀ hb.le h).trans hn)
  obtain ⟨G, dense, few⟩ := family j ht
  rw [← pow_mul, Nat.mul_comm k j, pow_mul] at lo
  have lower := dense.trans (Nat.mul_le_mul_left A (alter k hk B _ n lo G few))
  rw [← mul_assoc A] at lower
  rw [← pow_mul, Nat.mul_comm k (j + 1), pow_mul, pow_succ] at hi
  calc
    n ^ (k + 1) ≤ ((2 ^ j * 2) ^ k) ^ (k + 1) := Nat.pow_le_pow_left hi.le _
    _ = (2 ^ (k + 1) * (2 ^ j) ^ (k + 1)) ^ k := by
      rw [← pow_mul, Nat.mul_comm k (k + 1), pow_mul, mul_pow (2 ^ j) 2,
        Nat.mul_comm ((2 ^ j) ^ (k + 1))]
    _ ≤ _ := by
      rw [← mul_pow _ (extremalNumber n (cycleGraph (2 * k))), mul_assoc (2 ^ (k + 1))]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lower) _

end OMA.R_Erdos572_erdos_572_R2_H2_R1
