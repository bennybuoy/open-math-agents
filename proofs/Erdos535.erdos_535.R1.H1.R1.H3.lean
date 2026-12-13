import OMAReductions.R_Erdos535_erdos_535_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R1_H1_R1.H3 := by
  intro a b e ha hb heA heB d
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hg : a.gcd b ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b ha)
  have full : ∀ p ∈ (a.gcd b).primeFactors,
      (a.gcd b).factorization p = e p ∧ a.factorization p = e p := by
    rw [Nat.primeFactors_gcd ha0 hb0]
    intro p hp
    obtain ⟨hpA, hpB⟩ := Finset.mem_inter.mp hp
    refine ⟨?_, heA p hpA⟩
    rw [Nat.factorization_gcd ha0 hb0]
    change min (a.factorization p) (b.factorization p) = e p
    rw [heA p hpA, heB p hpB, min_self]
  have hd : a.gcd b = d := by
    unfold d
    rw [← Nat.primeFactors_gcd ha0 hb0]
    refine (Nat.prod_primeFactors_pow_factorization hg).trans ?_
    exact Finset.prod_congr rfl fun p hp => by rw [(full p hp).1]
  refine ⟨hd, ?_⟩
  rw [← hd]
  have hdiv := Nat.gcd_dvd_left a b
  refine ⟨a / a.gcd b, (Nat.mul_div_cancel' hdiv).symm, ?_⟩
  have hq : a / a.gcd b ≠ 0 := by
    intro hz
    have h := Nat.mul_div_cancel' hdiv
    rw [hz, mul_zero] at h
    exact ha0 h.symm
  apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hg))) Nat.one_ne_zero
  intro p
  rw [Nat.factorization_gcd hq hg, Nat.factorization_div hdiv, Nat.factorization_one]
  change min (a.factorization p - (a.gcd b).factorization p) ((a.gcd b).factorization p) = 0
  by_cases hp : p ∈ (a.gcd b).primeFactors
  · rw [(full p hp).1, (full p hp).2]
    omega
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    omega
