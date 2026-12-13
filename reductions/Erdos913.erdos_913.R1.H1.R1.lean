import OMAReductions.R_Erdos913_erdos_913_R1

namespace OMA.R_Erdos913_erdos_913_R1_H1_R1

-- Lower sieve estimate on arbitrarily large dyadic intervals. Allow values
-- with two large factors to survive. Use base-two logarithms for the scale.
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    X / (100 * (Nat.log 2 X) ^ 2) <
      ((Finset.Ioc X (2 * X)).filter fun p : ℕ =>
        p.Prime ∧ 2 * p < (8 * p ^ 2 - 1).minFac).card

-- Upper sieve estimate for the middle divisors. This counts even values
-- having a small factor, and requires no primality of the cofactor.
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B < X →
    ((Finset.Ioc X (2 * X)).filter fun p : ℕ =>
      p.Prime ∧ ∃ d ∈ Finset.Ioc (2 * p) (3 * p),
        Nat.Prime d ∧ d ∣ 8 * p ^ 2 - 1).card ≤
      X / (100 * (Nat.log 2 X) ^ 2)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2 * p < (8 * p ^ 2 - 1).minFac →
    ¬ (8 * p ^ 2 - 1).Prime →
    ∃ d ∈ Finset.Ioc (2 * p) (3 * p), Nat.Prime d ∧ d ∣ 8 * p ^ 2 - 1

theorem middle_divisor : H3 := by
  intro p hp hlarge hcomp
  have hpos : 1 < 8 * p ^ 2 - 1 := by
    have hs : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  refine ⟨_, Finset.mem_Ioc.mpr ⟨hlarge, ?_⟩, Nat.minFac_prime (ne_of_gt hpos),
    Nat.minFac_dvd _⟩
  have hs := Nat.minFac_sq_le_self (by omega : 0 < 8 * p ^ 2 - 1) hcomp
  by_contra! h
  have ht := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [mul_pow] at ht
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos913_erdos_913_R1.H1 := by
  intro lower upper middle
  obtain ⟨B, hB⟩ := upper
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨X, hX, hcount⟩ := lower (max N B)
  obtain ⟨hN, hBX⟩ := max_lt_iff.mp hX
  obtain ⟨p, hp, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (hB X hBX) hcount)
  obtain ⟨hint, hprime, hrough⟩ := Finset.mem_filter.mp hp
  refine ⟨p, ⟨hprime, ?_⟩, hN.trans (Finset.mem_Ioc.mp hint).1⟩
  by_contra hcomp
  exact hmiss (Finset.mem_filter.mpr ⟨hint, hprime, middle p hprime hrough hcomp⟩)

end OMA.R_Erdos913_erdos_913_R1_H1_R1
