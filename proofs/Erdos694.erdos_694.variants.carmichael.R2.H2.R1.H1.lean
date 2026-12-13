import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos694_erdos_694_variants_carmichael_R2_H2_R1.H1 := by
  intro m k s g hm hs d n
  let c := ∑ p ∈ s, (g p).factorization 2
  let a := fun p => g p / 2 ^ (g p).factorization 2
  have hd : 0 < d := Finset.prod_pos fun p hp => (hs p hp).2.2
  have splitD : d = 2 ^ c * ∏ p ∈ s, a p := by
    unfold c
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (Nat.mul_div_cancel' (Nat.ordProj_dvd (g p) 2)).symm
  have h2 : 2 ∉ s := fun h => (hs 2 h).2.1 rfl
  constructor
  · rintro ⟨hdiv, hsub⟩
    let q := n / d
    have eqn : n = d * q := (Nat.mul_div_cancel' hdiv).symm
    have hmpos : 0 < m := by obtain ⟨b, hb⟩ := hm; omega
    have hn : n ≠ 0 := by unfold n; positivity
    have hq : q ≠ 0 := right_ne_zero_of_mul (eqn ▸ hn : d * q ≠ 0)
    have hodd : ¬ 2 ∣ m := by obtain ⟨b, hb⟩ := hm; omega
    have hk : k = c + q.factorization 2 := by
      calc
        k = n.factorization 2 := by
          unfold n
          rw [Nat.factorization_mul (by positivity) hmpos.ne', Finsupp.add_apply,
            Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hodd,
            add_zero]
        _ = _ := by
          rw [eqn, Nat.factorization_mul hd.ne' hq, Finsupp.add_apply]
          exact congrArg (· + q.factorization 2)
            (Nat.factorization_prod_apply (g := g) (S := s) fun p hp => (hs p hp).2.2.ne')
    have splitQ : q = 2 ^ q.factorization 2 * ∏ p ∈ s, p ^ q.factorization p := by
      rw [← Finset.prod_insert (f := fun p : ℕ => p ^ q.factorization p) h2]
      refine (Nat.prod_factorization_pow_eq_self hq).symm.trans ?_
      apply Finset.prod_subset hsub
      intro p _ hp
      have hz : q.factorization p = 0 := by
        by_contra h
        exact hp (Finsupp.mem_support_iff.mpr h)
      simp [hz]
    refine ⟨by change c ≤ k; omega, fun p => q.factorization p, ?_⟩
    rw [Finset.prod_mul_distrib]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k by positivity)
    calc
      2 ^ k * m = d * q := eqn
      _ = _ := by
        conv_lhs => rw [splitD, splitQ]
        rw [hk, pow_add]
        unfold a
        ac_rfl
  · rintro ⟨hle, e, he⟩
    change c ≤ k at hle
    let q := 2 ^ (k - c) * ∏ p ∈ s, p ^ e p
    have eqn : n = d * q := by
      unfold n q
      rw [he, Finset.prod_mul_distrib, splitD]
      conv_lhs => lhs; rw [← Nat.add_sub_of_le hle, pow_add]
      ring
    refine ⟨⟨q, eqn⟩, ?_⟩
    rw [eqn, Nat.mul_div_cancel_left _ hd]
    intro p hp
    obtain ⟨pp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases pp.dvd_mul.mp hpd with h | h
    · exact Finset.mem_insert.mpr (.inl (Nat.prime_eq_prime_of_dvd_pow pp Nat.prime_two h))
    · obtain ⟨r, hr, hpr⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
      rw [Nat.prime_eq_prime_of_dvd_pow pp (hs r hr).1 hpr]
      exact Finset.mem_insert_of_mem hr
