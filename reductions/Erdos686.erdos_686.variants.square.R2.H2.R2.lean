import OMAReductions.R_Erdos686_erdos_686_variants_square_R2

namespace OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R2

/-- Completing the square for triangular numbers. -/
def H1 : Prop :=
  ∀ t : ℕ, 8 * (t + 1).choose 2 + 1 = (2 * t + 1) ^ 2

/-- Only roots failing the divisor test need longer blocks. -/
def H2 : Prop :=
  ∀ s : ℕ, 2 ≤ s → (∀ n : ℕ, s ≠ 4 * n + 6) → ¬ (∃ d e x y : ℕ, d * e + 1 = s ^ 2 ∧
    d + e = 2 * s * (2 * x + 3) ∧ e = d + 2 * (2 * y + 7) ∧ x ≤ y) →
    ∃ k a b : ℕ, 3 ≤ k ∧ k ≤ a ∧ a + k ≤ b ∧
      b.choose k = s ^ 2 * a.choose k

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R2.H2 := by
  intro h₁ h₂ s hs
  by_cases hf : (∃ d e x y : ℕ, d * e + 1 = s ^ 2 ∧
    d + e = 2 * s * (2 * x + 3) ∧ e = d + 2 * (2 * y + 7) ∧ x ≤ y)
  · obtain ⟨d, e, x, y, hp, hsum, hdiff, hxy⟩ := hf
    refine ⟨2, x + 1 + 1, y + 3 + 1, le_rfl, by omega, by omega, ?_⟩
    have hsq : s ^ 2 * (2 * x + 3) ^ 2 =
        (2 * y + 7) ^ 2 + d * e := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      calc
        _ = (2 * s * (2 * x + 3)) ^ 2 := by ring
        _ = (d + e) ^ 2 := by rw [hsum]
        _ = _ := by rw [hdiff]; ring
    rw [show 2 * x + 3 = 2 * (x + 1) + 1 by ring,
        show 2 * y + 7 = 2 * (y + 3) + 1 by ring,
        ← h₁, ← h₁] at hsq
    nlinarith only [hsq, hp]
  have hex : ∀ n : ℕ, s ≠ 4 * n + 6 := by
    intro n hn
    subst s
    apply hf
    refine ⟨1, 16 * n ^ 2 + 48 * n + 35, n, 4 * n ^ 2 + 12 * n + 5,
      ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · omega
  obtain ⟨k, a, b, hk, ha, hab, he⟩ := h₂ s hs hex hf
  exact ⟨k, a, b, by omega, ha, hab, he⟩

end OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R2
