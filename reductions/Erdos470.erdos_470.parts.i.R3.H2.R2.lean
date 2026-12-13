import OMAReductions.R_Erdos470_erdos_470_parts_i_R3

/-!
A search by successive prime extensions. At each node m, the forbidden
primes are ratios A / (m - B) computed entirely from the old divisor sums.
The weight of a path is the product of the local factors (1 + 1/p).
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R2

open Finset

/-- Split a representation into terms prime to p and terms divisible by p,
dividing the latter by p. This is a finite divisor partition lemma. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → ¬ p ∣ m → (m * p).Pseudoperfect →
    ∃ a ⊆ m.divisors, ∃ b ⊆ m.properDivisors,
      (∑ d ∈ a, d) + p * (∑ d ∈ b, d) = m * p

/-- Find a finite path of fresh primes passing the local tests with
multiplicative weight at least four. -/
def H2 : Prop :=
  ∃ (k : ℕ) (m p : ℕ → ℕ) (w : ℕ → ℚ),
    m 0 = 1 ∧ w 0 = 1 ∧ 4 ≤ w k ∧
    ∀ i : ℕ, i < k →
      (p i).Prime ∧ ¬ p i ∣ m i ∧ (∀ a ⊆ (m i).divisors, ∀ b ⊆ (m i).properDivisors,
        (∑ d ∈ b, d) < m i → (∑ d ∈ a, d) ≠ p i * (m i - ∑ d ∈ b, d)) ∧
      m (i+1) = m i * p i ∧ w (i+1) = w i * (1 + 1 / (p i : ℚ))

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R3.H2 := by
  rintro split ⟨k, m, p, w, hm, hw, bound, step⟩
  have inv (i : ℕ) (hi : i ≤ k) :
      0 < m i ∧ ¬ (m i).Pseudoperfect ∧ Erdos470.AbundancyIndex (m i) = w i := by
    induction i with
    | zero =>
      rw [hm, hw]
      exact ⟨by decide, by decide, by simp [Erdos470.AbundancyIndex]⟩
    | succ i ih =>
      obtain ⟨pos, bad, eq⟩ := ih (by omega)
      obtain ⟨hp, fresh, ok, nextM, nextW⟩ := step i hi
      rw [nextM, nextW]
      refine ⟨Nat.mul_pos pos hp.pos, ?_, ?_⟩
      · intro h
        obtain ⟨a, ha, b, hb, hs⟩ := split _ _ hp fresh h
        rw [mul_comm (m i)] at hs
        have le : (∑ d ∈ b, d) ≤ m i :=
          Nat.le_of_mul_le_mul_left (by omega : p i * (∑ d ∈ b, d) ≤ p i * m i) hp.pos
        rcases le.eq_or_lt with he | hl
        · exact bad ⟨pos, b, hb, he⟩
        · apply ok a ha b hb hl
          rw [Nat.mul_sub]
          omega
      · have cop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr fresh).symm
        have sp : (∑ d ∈ (p i).divisors, d) = 1 + p i := by
          simpa [Finset.sum_range_succ] using
            (Nat.sum_divisors_prime_pow (k := 1) (f := fun d : ℕ => d) hp)
        rw [← eq]
        unfold Erdos470.AbundancyIndex
        rw [Nat.Coprime.sum_divisors_mul cop, sp]
        push_cast
        have hq : (p i : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have mq : (m i : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
        field_simp
        <;> ring
  obtain ⟨pos, bad, eq⟩ := inv k le_rfl
  rw [← eq] at bound
  refine ⟨m k, ⟨?_, bad⟩, bound⟩
  rw [Nat.abundant_iff_sum_divisors]
  unfold Erdos470.AbundancyIndex at bound
  have mq : (0 : ℚ) < m k := by exact_mod_cast pos
  have h := (le_div_iff₀ mq).mp bound
  have lt : (2 : ℚ) * m k < ↑(∑ d ∈ (m k).divisors, d) := by linarith
  exact_mod_cast lt

end OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R2
