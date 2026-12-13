import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R1

/-!
The triangle exponent 5/16 is below 1/3, so the reported lower bound
(c k^(1/3) / log k)^k for Problem 183 suffices for H1.
H2 asks for a new colour elimination estimate for pentagons. A possible
route would be to retain a fraction 1/(A k) of the vertices while
eliminating four colours. The proof iterates the estimate separately
in each residue class and absorbs all exponential losses in k^k.
-/

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1_H2_R1

open SimpleGraph

/-- A fixed power lower bound for the triangle Ramsey number. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, k ^ (5 * k) ≤ multicolourGraphRamsey k (completeGraph (Fin 3)) ^ 16

/-- Removing four colours costs at most a linear factor in the number of colours. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ k : ℕ, 1 ≤ k →
    multicolourGraphRamsey (k + 4) (cycleGraph 5) ≤
      A * (k + 4) * multicolourGraphRamsey k (cycleGraph 5)

lemma iterate_bound (f : ℕ → ℕ) (A : ℕ)
    (step : ∀ k : ℕ, 1 ≤ k → f (k + 4) ≤ A * (k + 4) * f k) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → f k ^ 4 ≤ (B * k) ^ k := by
  let B := A + f 1 ^ 4 + f 2 ^ 4 + f 3 ^ 4 + f 4 ^ 4 + 1
  refine ⟨B, by unfold B; omega, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases small : k ≤ 4
    · have base : f k ^ 4 ≤ B := by
        interval_cases k <;> unfold B <;> omega
      exact base.trans ((Nat.le_mul_of_pos_right B hk).trans (Nat.le_self_pow (by omega) _))
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 4 := ⟨k - 4, by omega⟩
    calc
      f (j + 4) ^ 4 ≤ (A * (j + 4) * f j) ^ 4 := Nat.pow_le_pow_left (step j (by omega)) _
      _ = (A * (j + 4)) ^ 4 * f j ^ 4 := mul_pow _ _ _
      _ ≤ (B * (j + 4)) ^ 4 * (B * (j + 4)) ^ j := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (show A ≤ B by unfold B; omega)) _
        · exact (ih j (by omega) (by omega)).trans
            (Nat.pow_le_pow_left (Nat.mul_le_mul_left B (by omega)) _)
      _ = (B * (j + 4)) ^ (j + 4) := by rw [pow_add, mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1.H2 := by
  rintro ⟨N, lower⟩ ⟨A, step⟩ M
  obtain ⟨B, hB, upper⟩ := iterate_bound (fun k => multicolourGraphRamsey k (cycleGraph 5)) A step
  refine ⟨max N (M ^ 16 * B ^ 4 + 1), ?_⟩
  intro k hk
  have kp : 1 ≤ k := by omega
  have lo := lower k (by omega)
  constructor
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by decide : 16 ≠ 0)] at lo
    exact (Nat.pow_pos kp).not_ge lo
  apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity)
  refine le_trans ?_ lo
  rw [mul_pow]
  calc
    _ ≤ (M ^ 16) ^ k * ((B * k) ^ k) ^ 4 := by
      apply Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
      rw [show 16 = 4 * 4 by decide, pow_mul]
      exact Nat.pow_le_pow_left (upper k kp) _
    _ = ((M ^ 16 * B ^ 4) * k ^ 4) ^ k := by
      rw [← pow_mul (B * k), Nat.mul_comm k 4, pow_mul, ← mul_pow, mul_pow B, ← mul_assoc]
    _ ≤ (k * k ^ 4) ^ k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = k ^ (5 * k) := by rw [pow_mul, show k ^ 5 = k * k ^ 4 by ring]

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1_H2_R1
