import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2

/-! The forced factors at 5 and 3 exhaust their occurrences on the right. -/

private lemma prime_mem_of_prod {r : ℕ} (hr : r.Prime) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) (hd : r ∣ ∏ p ∈ S, p) : r ∈ S := by
  obtain ⟨p, hp, dp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hs p hp)).mp dp]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2.H1 := by
  intro a h S ha hm hh b u hs eqn
  have primeS := fun p hp => (hs p hp).1
  have cleanBase (r : ℕ) (hr : r.Prime) (hr2 : ¬ r ∣ 2)
      (hr19 : ¬ r ∣ 19) (hr181 : ¬ r ∣ 181) : ¬ r ∣ 2 * b := by
    unfold b
    simp only [hr.dvd_mul, hr2, false_or]
    rintro (d | d | d)
    · exact hr2 (hr.dvd_of_dvd_pow d)
    · exact hr19 (hr.dvd_of_dvd_pow d)
    · exact hr181 (hr.dvd_of_dvd_pow d)
  have b5 := cleanBase 5 (by decide) (by decide) (by decide) (by decide)
  have b3 := cleanBase 3 (by decide) (by decide) (by decide) (by decide)
  have oddpart : ¬ 2 ∣ 19 ^ 2 * 181 ^ h := by
    intro d
    rcases Nat.prime_two.dvd_mul.mp d with d | d
    · norm_num at d
    · exact (by decide : ¬ 2 ∣ 181) (Nat.prime_two.dvd_of_dvd_pow d)
  have fac : b.factorization 2 = a := by
    unfold b
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd oddpart,
      add_zero]
  have mem2 : 2 ∈ b.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac]
    omega
  have du : 5 ∣ u := by
    have z := Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) mem2
    rw [fac] at z
    apply dvd_trans _ z
    have e : a = 4 * (a / 4) + 2 := by omega
    rw [e, pow_add, pow_mul]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^4)]
    norm_num
  have memRight (r : ℕ) (hr : r.Prime) (hb : ¬ r ∣ 2*b)
      (d : r ∣ u * ∏ p ∈ S, (1+p)) : r ∈ S := by
    rw [eqn] at d
    exact prime_mem_of_prod hr primeS ((hr.dvd_mul.mp d).resolve_left hb)
  have m5 := memRight 5 (by decide) b5 (dvd_mul_of_dvd_left du _)
  have d6 := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) m5
  have m3 := memRight 3 (by decide) b3
    (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 1+5) d6) _)
  refine ⟨m5, m3, ?_⟩
  have m3' := Finset.mem_erase.mpr (And.intro (by decide : 3 ≠ 5) m3)
  rw [← Finset.mul_prod_erase S (fun p => 1+p) m5,
      ← Finset.mul_prod_erase S (fun p => p) m5,
      ← Finset.mul_prod_erase (S.erase 5) (fun p => 1+p) m3',
      ← Finset.mul_prod_erase (S.erase 5) (fun p => p) m3'] at eqn
  let T := (S.erase 5).erase 3
  obtain ⟨k, hk⟩ := du
  have reduced : 8*k*(∏ p ∈ T, (1+p)) = 2*b*(∏ p ∈ T, p) := by
    dsimp [T]
    rw [hk] at eqn
    linarith only [eqn]
  intro p hp h5 h3
  have pt : p ∈ T := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h5,hp⟩⟩
  have noDiv (r : ℕ) (hr : r.Prime) (hb : ¬ r ∣ 2*b) (out : r ∉ T) :
      ¬ r ∣ 1+p := by
    intro d
    have dp := dvd_trans d (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) pt)
    have dr := dvd_mul_of_dvd_right dp (8*k)
    rw [reduced] at dr
    apply out
    apply prime_mem_of_prod hr _ ((hr.dvd_mul.mp dr).resolve_left hb)
    exact fun x hx => primeS x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  change Nat.Coprime (1+p) (3*5)
  rw [Nat.coprime_mul_iff_right]
  exact ⟨((Nat.prime_three.coprime_iff_not_dvd).mpr (noDiv 3 (by decide) b3 (by simp [T]))).symm,
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr
      (noDiv 5 (by decide) b5 (by simp [T])))).symm⟩
