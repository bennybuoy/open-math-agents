import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H2_R2

/-- Intersect the two exponent conditions by taking their gcd. -/
def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ a + 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    p ^ 2 ∣ 2 ^ (Nat.gcd (2 * a) (p - 1)) - 1

/-- Bound the common exponent for the exceptional square divisors. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ n.factorization 2 + 1 →
    ¬ p ∣ n.factorization 2 →
    p ^ 2 ∣ 2 ^ (Nat.gcd (2 * n.factorization 2) (p - 1)) - 1 →
    Nat.gcd (2 * n.factorization 2) (p - 1) ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2.H2 := by
  rintro h ⟨D, hD⟩
  refine ⟨2 ^ D, ?_⟩
  intro n hn hc p hp hs ha hw
  let g := Nat.gcd (2 * n.factorization 2) (p - 1)
  have hd : p ^ 2 ∣ 2 ^ g - 1 := h _ _ hp hs hw
  have hb : g ≤ D := hD n hn hc p hp hs ha hd
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by have := hp.two_le; omega)
  have hx : 1 < (2 : ℕ) ^ g := Nat.one_lt_pow hpos.ne' (by decide)
  have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ g - 1)
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
  exact (hle.trans (Nat.sub_le _ _)).trans (Nat.pow_le_pow_right (by decide) hb)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H2_R2
