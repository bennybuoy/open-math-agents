import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1.H1 := by
  intro a d p c S hd hlt hda ho hp hS hseed
  obtain ⟨n, rfl⟩ := hda
  rw [Nat.mul_div_cancel_left _ hd] at ho
  have hn : n ≠ 1 := by
    rintro rfl
    simp at hlt
  obtain ⟨l, hl, k, rfl⟩ := Nat.exists_prime_and_dvd hn
  have hlo := (Nat.odd_mul.mp ho).1
  have hko := (Nat.odd_mul.mp ho).2
  let e := d * k
  have ha : d * (l * k) = e * l := by dsimp [e]; ring
  refine ⟨e, l, hl, hlo, ha, ?_, hp.trans ?_⟩
  · by_cases hc : l ∣ c
    · exact Or.inl hc
    right
    apply hl.coprime_iff_not_dvd.mpr
    intro he
    have hx : (l : ℤ) ∣ (2 : ℤ) ^ e - (-1) := by
      simpa using (show (l : ℤ) ∣ (2 : ℤ) ^ e + 1 by exact_mod_cast he)
    have hs := dvd_geom_sum₂_self hx
    have hsq := mul_dvd_mul hs hx
    rw [geom_sum₂_mul, hlo.neg_one_pow, sub_neg_eq_add] at hsq
    have hnatsq : l * l ∣ 2 ^ (e * l) + 1 := by
      rw [pow_mul]
      exact_mod_cast hsq
    rw [ha] at hseed
    have hprod : l ^ 2 ∣ ∏ q ∈ S, q := ((hl.coprime_iff_not_dvd.mpr hc).pow_left 2).dvd_of_dvd_mul_left
      (by simpa [pow_two] using hnatsq.trans hseed)
    have hfree : Squarefree (∏ q ∈ S, q) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun x hx y hy hne => ?_)
        (fun x hx => (hS x hx).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx) (hS y hy)).mpr hne)
    exact hl.not_isUnit (hfree l (by simpa [pow_two] using hprod))
  · simpa [e, pow_mul] using hko.nat_add_dvd_pow_add_pow (2 ^ d) 1
