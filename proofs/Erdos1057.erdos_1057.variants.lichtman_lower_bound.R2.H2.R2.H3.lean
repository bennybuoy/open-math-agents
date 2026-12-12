import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2.H3 := by
  intro S hcard hp hdiv b hb hcop
  let n := ∏ p ∈ S, p
  have hmany : 2 ≤ n.primeFactors.card := by
    rw [show n.primeFactors = S from Nat.primeFactors_prod hp]
    exact hcard
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.prod_primes_dvd _ (fun p h => (hp p h).prime)
    intro p h
    have hc : b.Coprime p :=
      hcop.symm.of_dvd_right (Finset.dvd_prod_of_mem id h)
    have he := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime (hp p h)] at he
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ hb)).mp
    obtain ⟨k, hk⟩ := hdiv p h
    rw [hk, pow_mul]
    simpa only [one_pow] using (he.pow k).symm
  · intro hn
    rw [Nat.Prime.primeFactors hn, Finset.card_singleton] at hmany
    omega
  · change 1 < n
    by_contra h
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with h0 | h1 <;> simp [*] at hmany
