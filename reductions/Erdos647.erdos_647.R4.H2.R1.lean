import OMAReductions.R_Erdos647_erdos_647_R4

namespace OMA.R_Erdos647_erdos_647_R4_H2_R1

/-- The budget for a shift times a fresh prime. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → k.divisors.card * 2 ≤ k + 2

/-- A first-moment sieve. Each tail shift can be counted independently.
N is a common upper bound on the candidate interval. -/
def H2 : Prop :=
  ∃ (b N : ℕ) (s : Finset ℕ), 6 ≤ b ∧
    (∀ n ∈ s, n ≤ N ∧ 24 < n ∧ ∀ k : ℕ, 0 < k → k ≤ b →
      ∃ p : ℕ, p.Prime ∧ k < p ∧ n - k = k * p) ∧
    (∑ k ∈ Finset.Ioc b N, (s.filter fun n => k < n ∧ (k + 3)^6 ≤ 139^6 * (n - k) ∧
    k + 2 < (n - k).divisors.card).card) < s.card

theorem budget : H1 := by
  intro k hk
  have sub : k.properDivisors ⊆ Finset.Icc 1 (k / 2) := by
    intro d hd
    obtain ⟨h, lt⟩ := Nat.mem_properDivisors.mp hd
    have pos := Nat.pos_of_mem_properDivisors hd
    obtain ⟨r, hr⟩ := h
    have two : 2 ≤ r := by
      by_contra! hsmall
      have := Nat.mul_le_mul_left d (show r ≤ 1 by omega)
      omega
    have := Nat.mul_le_mul_left d two
    exact Finset.mem_Icc.mpr ⟨pos, by omega⟩
  have h := Finset.card_le_card sub
  rw [Nat.card_Icc] at h
  rw [← Nat.insert_self_properDivisors hk.ne',
    Finset.card_insert_of_notMem Nat.self_notMem_properDivisors]
  omega

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R4.H2 := by
  rintro cost ⟨b, N, s, _, pool, small⟩
  let rejected := fun k : ℕ => s.filter fun n => k < n ∧ (k + 3)^6 ≤ 139^6 * (n - k) ∧
    k + 2 < (n - k).divisors.card
  have miss : ¬ s ⊆ (Finset.Ioc b N).biUnion rejected := by
    intro sub
    exact (not_lt_of_ge ((Finset.card_le_card sub).trans Finset.card_biUnion_le)) small
  obtain ⟨n, hn, good⟩ := Finset.not_subset.mp miss
  obtain ⟨upper, hn24, front⟩ := pool n hn
  refine ⟨n, hn24, fun k hk hkn cut => ?_⟩
  have hm : n - k ≠ 0 := (Nat.sub_pos_of_lt hkn).ne'
  refine ⟨(n-k).primeFactors, (n-k).factorization, 1, 2, 0,
    fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_, by simp, by decide,
    by simp, by decide, ?_⟩
  · simpa using (Nat.prod_primeFactors_pow_factorization hm).symm
  rw [pow_zero, mul_one, ← Nat.card_divisors hm]
  by_cases h : k ≤ b
  · obtain ⟨p, hp, hkp, eq⟩ := front k hk h
    have cp : k.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_le_of_lt hkp) (Nat.le_of_dvd hk hd))).symm
    have pc : p.divisors.card = 2 := by
      simpa [ArithmeticFunction.sigma_zero_apply] using
        (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
    rw [eq, Nat.Coprime.card_divisors_mul cp, pc]
    exact cost k hk
  by_contra! bad
  exact good (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
    Finset.mem_filter.mpr ⟨hn, hkn, cut, bad⟩⟩)

end OMA.R_Erdos647_erdos_647_R4_H2_R1
