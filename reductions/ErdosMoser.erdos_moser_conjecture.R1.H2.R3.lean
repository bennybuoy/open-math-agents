import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3

open ErdosMoser

-- A unit multiple of a complete power sum with small residue forces
-- a reciprocal-prime relation. In the power-sum congruence modulo n,
-- every odd p | n must contribute, since otherwise p divides c.
-- The prime 2 always contributes for positive even k.
def H1 : Prop :=
  ∀ k n a c : ℕ, 0 < k → Even k → 0 < n → Nat.Coprime a n →
    (c = 1 ∨ c = 2 ∨ c = 4) →
    a ^ k * powerSum k n ≡ c [MOD n] →
    n ∣ c + ∑ p ∈ n.primeFactors, n / p

-- Shift the endpoint by one, and reflect the two halves of the
-- complete sums at the odd moduli. Doubling the bases clears 2m ≡ ±1.
def H2 : Prop :=
  ∀ k m : ℕ, 0 < k → 2 ≤ m → Even k → powerSum k m = m ^ k →
    powerSum k (m - 1) ≡ 1 [MOD m - 1] ∧
    powerSum k (m + 1) ≡ 2 [MOD m + 1] ∧
    2 ^ k * powerSum k (2 * m - 1) ≡ 2 [MOD 2 * m - 1] ∧
    2 ^ k * powerSum k (2 * m + 1) ≡ 4 [MOD 2 * m + 1]

-- The remaining simultaneous divisibility problem has no exponent.
def H3 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    (m - 1) ∣ 1 + ∑ p ∈ (m - 1).primeFactors, (m - 1) / p →
    (m + 1) ∣ 2 + ∑ p ∈ (m + 1).primeFactors, (m + 1) / p →
    (2 * m - 1) ∣ 2 + ∑ p ∈ (2 * m - 1).primeFactors, (2 * m - 1) / p →
    ¬ (2 * m + 1) ∣ 4 + ∑ p ∈ (2 * m + 1).primeFactors, (2 * m + 1) / p

theorem main : H1 → H2 → H3 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H2 := by
  intro h1 h2 h3 k m hk hm he eq
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 1 := by omega
    subst m
    simp [powerSum] at eq
  obtain ⟨u, v, w, z⟩ := h2 k m hk hm2 he eq
  have hm3 : 3 ≤ m := by
    by_contra h
    have : m = 2 := by omega
    subst m
    have hi : Finset.Ico 1 (2 : ℕ) = {1} := by decide
    have hp : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
    simp [powerSum, hi] at eq
    omega
  apply h3 m hm3
  · exact h1 k _ 1 1 hk he (by omega) (by simp) (by decide) (by simpa using u)
  · exact h1 k _ 1 2 hk he (by omega) (by simp) (by decide) (by simpa using v)
  · exact h1 k _ 2 2 hk he (by omega) (by rw [Nat.coprime_two_left, Nat.odd_iff]; omega)
      (by decide) w
  · exact h1 k _ 2 4 hk he (by omega) (by rw [Nat.coprime_two_left, Nat.odd_iff]; omega)
      (by decide) z

end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3
