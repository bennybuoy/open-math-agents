import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R2_H2_R2.H2 := by
  intro P l x y k d hk hd hc hP
  let f := fun A : Finset ℕ => ∏ p ∈ A, p
  have recover : ∀ A ∈ P.powersetCard k, (f A).primeFactors = A := by
    intro A hA
    exact Nat.primeFactors_prod fun p hp => (hP p ((Finset.mem_powersetCard.mp hA).1 hp)).1
  refine ⟨(P.powersetCard k).image f, ?_, ?_⟩
  · have hinj : Set.InjOn f ↑(P.powersetCard k) := by
      intro A hA B hB he
      exact (recover A hA).symm.trans ((congrArg Nat.primeFactors he).trans (recover B hB))
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
    have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k hd
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      k.factorial * d^k ≤ k^k * d^k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
      _ = (d * k)^k := by rw [← mul_pow, mul_comm k d]
      _ ≤ (P.card + 1 - k)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_sub_le_descFactorial _ _
  · intro m hm
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hs, ha⟩ := Finset.mem_powersetCard.mp hA
    have hpos : 0 < f A := Finset.prod_pos fun p hp => (hP p (hs hp)).1.pos
    have ht : (f A).totient = ∏ p ∈ A, (p - 1) := by
      have he := Nat.totient_mul_prod_primeFactors (f A)
      rw [recover A hA, mul_comm (f A)] at he
      exact Nat.eq_of_mul_eq_mul_right hpos he
    rw [ht]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (ha.symm ▸ hk : 0 < A.card)
      have hl := (hP p (hs hp)).2.1
      apply le_trans (show l ≤ p - 1 by omega)
      apply Nat.le_of_dvd _ (Finset.dvd_prod_of_mem (fun a : ℕ => a - 1) hp)
      exact Finset.prod_pos fun a ha' => Nat.sub_pos_of_lt (hP a (hs ha')).1.one_lt
    · calc
        _ ≤ ∏ _p ∈ A, x := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          fun p hp => (Nat.sub_le p 1).trans (hP p (hs hp)).2.2.1
        _ = x^k := by rw [Finset.prod_const, ha]
    · intro q hq hdiv
      obtain ⟨p, hp, hdvd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdiv
      exact (hP p (hs hp)).2.2.2 q hq hdvd
