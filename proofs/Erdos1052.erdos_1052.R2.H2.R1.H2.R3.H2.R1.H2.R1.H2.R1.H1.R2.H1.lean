import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2

/-! Split the product into coprime factors and bound the largest excess prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro d c A T hd hd2 hdT hc hT hdiv he
  obtain ⟨u, hu⟩ := hdiv
  have hpf := Nat.primeFactors_prod (fun p hp => (hT p hp).1)
  have hsq : Squarefree (c * u) := by
    rw [← hu]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (hT p hp).1.squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hT p hp).1 (hT q hq).1).mpr hpq)
  obtain ⟨hcu, hsc, hsu⟩ := Nat.squarefree_mul_iff.mp hsq
  have hsplit : c.primeFactors ∪ u.primeFactors = T := by
    rw [← Nat.primeFactors_mul hc.ne' hsu.ne_zero, ← hu, hpf]
  have hdis : Disjoint c.primeFactors u.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hp hpu
    exact ((Nat.mem_primeFactors.mp hp).1.coprime_iff_not_dvd.mp
      (hcu.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1)) (Nat.mem_primeFactors.mp hpu).2.1
  have hud : ¬ d ∣ u := fun hh => hdT (hsplit ▸ Finset.mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨hd, hh, hsu.ne_zero⟩))
  have eqn : (1 + d) * (∏ p ∈ T, (1 + p)) = A * u := by
    rw [hu] at he
    exact Nat.eq_of_mul_eq_mul_left hc (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he)
  refine ⟨u, hsu, Nat.coprime_mul_iff_right.mpr ⟨(hd.coprime_iff_not_dvd.mpr hud).symm, hcu.symm⟩,
    ?_, hu.symm, ?_⟩
  · intro p hp
    let m := u.primeFactors.max' ⟨p, hp⟩
    have hm := u.primeFactors.max'_mem ⟨p, hp⟩
    change m ∈ u.primeFactors at hm
    have hpm : p ≤ m := Finset.le_max' _ _ hp
    have hmT : m ∈ T := hsplit ▸ Finset.mem_union_right _ hm
    have hmp := (hT m hmT).1
    have lift_lt (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hv : m ∣ 1 + r) : m < r := by
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) hv
      have hne : m ≠ r := by
        rintro rfl
        exact hmp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl m)).mpr hv)
      have ho := hr.odd_of_ne_two hr2
      have ho' := hmp.odd_of_ne_two (hT m hmT).2
      obtain ⟨a, ha⟩ := ho
      obtain ⟨b, hb⟩ := ho'
      omega
    have hv : m ∣ (1 + d) * (∏ r ∈ T, (1 + r)) := eqn ▸
      dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hm).2.1 A
    rw [Nat.primeFactors_mul hd.ne_zero hc.ne']
    rcases hmp.dvd_mul.mp hv with hv | hv
    · exact ⟨d, Finset.mem_union_left _ (by simp [hd.primeFactors]), lt_of_le_of_lt hpm (lift_lt d hd hd2 hv)⟩
    · obtain ⟨r, hr, hv⟩ := (hmp.prime.dvd_finsetProd_iff _).mp hv
      have hlt := lift_lt r (hT r hr).1 (hT r hr).2 hv
      rw [← hsplit, Finset.mem_union] at hr
      rcases hr with hr | hr
      · exact ⟨r, Finset.mem_union_right _ hr, lt_of_le_of_lt hpm hlt⟩
      · exact False.elim (hlt.not_ge (Finset.le_max' _ _ hr))
  · rw [← hsplit, Finset.prod_union hdis, ← Nat.mul_assoc] at eqn
    exact eqn
