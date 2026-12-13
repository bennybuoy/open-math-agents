import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R1

/-!
For each prime p the first multiple strictly after n has offset p - n % p.
As the second length grows, primes enter in order of these offsets. To
recover the first block's support one must include every old prime before
any new prime enters. Ties between old and new primes also prevent recovery.
This removes the second length entirely, with a uniform bound for all lengths.
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R1_H2_R1

def H1 : Prop :=
  ∀ n k p : ℕ, 0 < p →
    ((∃ i ∈ Finset.Icc 1 k, p ∣ n + i) ↔ p - n % p ≤ k)

theorem first_multiple : H1 := by
  intro n k p hp
  have hr := Nat.mod_lt n hp
  constructor
  · rintro ⟨i, hi, hd⟩
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    by_contra h
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show i < p by omega),
      Nat.mod_eq_of_lt (show n % p + i < p by omega)] at hz
    omega
  · intro h
    refine ⟨p - n % p, Finset.mem_Icc.mpr ⟨by omega, h⟩, n / p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div n p
    omega

/-- Either an old prime misses the entire window, a new prime enters
within three steps, or a new prime enters no later than an old one. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ n m : ℕ,
    N < n → n + k ≤ m → m ≤ 2 * (n + k) →
    (∃ p : ℕ, p.Prime ∧ p - n % p ≤ k ∧ k < p - m % p) ∨
    (∃ q : ℕ, q.Prime ∧ k < q - n % q ∧ q - m % q ≤ 3) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p - n % p ≤ k ∧ k < q - n % q ∧
      q - m % q ≤ p - m % p)

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_additional_condition_R1.H2 := by
  intro offsets obstruction k l hl hlk
  obtain ⟨N, hN⟩ := obstruction k (hl.trans hlk)
  refine ⟨N, ?_⟩
  intro n m hn hnm hm
  by_contra h
  have same : ∀ p : ℕ, p.Prime → (p - n % p ≤ k ↔ p - m % p ≤ l) := by
    intro p hp
    rw [← offsets n k p hp.pos, ← offsets m l p hp.pos]
    exact Classical.byContradiction fun hne => h ⟨p, hp, hne⟩
  rcases hN n m hn hnm hm with ⟨p, hp, old, late⟩ | ⟨q, hq, fresh, early⟩ |
    ⟨p, q, hp, hq, old, fresh, order⟩
  · exact (not_lt_of_ge (((same p hp).mp old).trans hlk)) late
  · exact (not_lt_of_ge ((same q hq).mpr (early.trans hl))) fresh
  · exact (not_lt_of_ge ((same q hq).mpr (order.trans ((same p hp).mp old)))) fresh

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R1_H2_R1
