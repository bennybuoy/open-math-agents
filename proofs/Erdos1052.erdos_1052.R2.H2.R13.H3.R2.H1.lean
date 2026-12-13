import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R13_H3_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R13

private lemma prod_mod_three (l : List ℕ) (h : ∀ p ∈ l, p % 3 = 1) :
    l.prod % 3 = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (fun q hq => h q (by simp [hq]))]

private lemma bad_factor (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fermatNumber k ∧ p % 3 ≠ 1 := by
  by_contra! h
  have hm := prod_mod_three (Nat.fermatNumber k).primeFactorsList
    (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList (by have := Nat.three_le_fermatNumber k; omega),
    Nat.fermatNumber] at hm
  have hd : 3 ∣ 2 ^ (2 ^ k) := Nat.dvd_of_mod_eq_zero (by omega)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H3_R2.H1 := by
  intro c hc
  have hf : ∀ p ∈ (↑c.primeFactors : Set ℕ), {k : ℕ | p ∣ Nat.fermatNumber k}.Finite := by
    intro p hp
    apply Set.Subsingleton.finite
    intro k hk l hl
    by_contra h
    exact (Nat.prime_of_mem_primeFactors hp).ne_one
      (Nat.eq_one_of_dvd_coprimes (Nat.coprime_fermatNumber_fermatNumber h) hk hl)
  refine (c.primeFactors.finite_toSet.biUnion hf).subset ?_
  rintro k ⟨j, T, hT, hd⟩
  obtain ⟨p, hp, hpk, hm⟩ := bad_factor k
  refine Set.mem_iUnion₂.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, ?_, hc.ne'⟩, hpk⟩
  rcases hp.dvd_mul.mp (hpk.trans hd) with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have he := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one
      subst p
      have ho := Nat.odd_iff.mp (Nat.odd_fermatNumber k)
      rw [Nat.mod_eq_zero_of_dvd hpk] at ho
      contradiction
    · exact h
  · obtain ⟨q, hq, hdq⟩ := prime_dvd_finset_prod hp h
    have he := ((Nat.dvd_prime (hT q hq).1).mp hdq).resolve_left hp.ne_one
    have := (hT q hq).2
    omega
