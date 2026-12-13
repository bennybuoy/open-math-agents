import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R2

/-!
Separate the odd multiplicative partition from its cost in powers of two.
A gap of two leaves room for one extra factor of two at the minimum
without admitting a second partition support.
-/

namespace OMA.R_Erdos694_erdos_694_variants_carmichael_R2_H2_R1

/-- Generic smooth quotient criterion for a family of positive integers
indexed by odd primes. Split each entry into its odd part and a power of
two, then distribute the odd primes of the quotient over their indices. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (s : Finset ℕ) (g : ℕ → ℕ), Odd m →
    (∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 ∧ 0 < g p) →
    let d := ∏ p ∈ s, g p
    let n := 2 ^ k * m
    (d ∣ n ∧ (n / d).primeFactors ⊆ insert 2 s) ↔
      (∑ p ∈ s, (g p).factorization 2) ≤ k ∧
      ∃ e : ℕ → ℕ, m = ∏ p ∈ s, (g p / 2 ^ (g p).factorization 2) * p ^ e p

/-- Find an odd integer whose cheapest multiplicative partition into
blocks oddPart(p−1) * p^e has a two-unit lead over every other support.
The cost of a block is the exponent of two in p−1. -/
def H2 : Prop :=
  ∃ m : ℕ, Odd m ∧
    let cost := fun s : Finset ℕ => ∑ p ∈ s, (p - 1).factorization 2
    let partition := fun s : Finset ℕ =>
      (∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) ∧
      ∃ e : ℕ → ℕ, m = ∏ p ∈ s, ((p - 1) / 2 ^ (p - 1).factorization 2) * p ^ e p
    ∃ s : Finset ℕ, partition s ∧
      ∀ t : Finset ℕ, partition t → t ≠ s → cost s + 2 ≤ cost t

theorem main : H1 → H2 → OMA.R_Erdos694_erdos_694_variants_carmichael_R2.H2 := by
  rintro splitOdd ⟨m, hm, s, ⟨hs, he⟩, gap⟩
  let cost := fun t : Finset ℕ => ∑ p ∈ t, (p - 1).factorization 2
  let d := fun t : Finset ℕ => ∏ p ∈ t, (p - 1)
  let b := 2 ^ cost s * m
  let n := 2 ^ (cost s + 1) * m
  have hn : 0 < n := by
    obtain ⟨a, ha⟩ := hm
    have hmpos : 0 < m := by omega
    unfold n
    positivity
  have valid (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p ∧ p ≠ 2) (k : ℕ) :=
    splitOdd m k t (fun p => p - 1) hm (fun p hp =>
      ⟨(ht p hp).1, (ht p hp).2, Nat.sub_pos_of_lt (ht p hp).1.one_lt⟩)
  have hb : d s ∣ b := ((valid s hs (cost s)).mpr ⟨le_rfl, he⟩).1
  have hpass : d s ∣ n ∧ (n / d s).primeFactors ⊆ insert 2 s :=
    (valid s hs (cost s + 1)).mpr ⟨Nat.le_succ _, he⟩
  refine ⟨n, hn, s, ?_, ?_⟩
  · ext t
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, htest⟩
      have hp (p : ℕ) (h : p ∈ t) : Nat.Prime p ∧ p ≠ 2 :=
        (Finset.mem_filter.mp (ht h)).2
      obtain ⟨hle, hpart⟩ := (valid t hp (cost s + 1)).mp htest
      by_contra hne
      exact (Nat.not_succ_le_self (cost s + 1)) (le_trans (gap t ⟨hp, hpart⟩ hne) hle)
    · rintro rfl
      refine ⟨?_, hpass⟩
      intro p hp
      have hd : p - 1 ∣ d t := Finset.dvd_prod_of_mem (fun i : ℕ => i - 1) hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨p - 1, Nat.mem_divisors.mpr ⟨hd.trans hpass.1, hn.ne'⟩,
          Nat.sub_add_cancel (hs p hp).1.pos⟩, hs p hp⟩
  · change 2 ∣ n / d s
    have hdpos := Nat.pos_of_dvd_of_pos hpass.1 hn
    have hnb : n = 2 * b := by unfold n b; rw [pow_succ]; ring
    obtain ⟨u, hu⟩ := hb
    rw [hnb, hu, Nat.mul_left_comm, Nat.mul_div_cancel_left _ hdpos]
    exact dvd_mul_right _ _

end OMA.R_Erdos694_erdos_694_variants_carmichael_R2_H2_R1
