import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3_H2_R1

private theorem countFactors (a m : ℕ) (ha : 1 < a) (hb : a ≤ 5) (hm : 0 < m) :
    (a^m - 1).primeFactors.card ≤ 3*m := by
  have h : 1 < a^m := one_lt_pow₀ ha hm.ne'
  apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).le_iff_le.mp
  calc
    _ ≤ ∏ p ∈ (a^m - 1).primeFactors, p :=
      Finset.pow_card_le_prod _ id 2 fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ a^m - 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    _ ≤ (2^3)^m := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) _)
    _ = _ := (pow_mul _ _ _).symm

private theorem inFactors (a m p : ℕ) (ha : 1 < a) (hm : 0 < m) (hp : p.Prime)
    (h : (a : ZMod p)^m = 1) : p ∈ (a^m - 1).primeFactors := by
  have ht : 1 < a^m := one_lt_pow₀ ha hm.ne'
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩
  apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
  rw [Nat.cast_sub ht.le, Nat.cast_pow, Nat.cast_one, h, sub_self]

theorem OMA.solution : OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3_H2_R1.H2 := by
  refine ⟨36, ?_⟩
  intro N hN
  let M := 2 * N^48
  let F (m : ℕ) := (2^m - 1 : ℕ).primeFactors ∪ (3^m - 1 : ℕ).primeFactors ∪
    (5^m - 1 : ℕ).primeFactors
  refine ⟨(Finset.Icc 1 M).biUnion F, ?_, ?_⟩
  · calc
      _ ≤ (Finset.Icc 1 M).card * (9*M) := by
        apply Finset.card_biUnion_le_card_mul
        intro m hm
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
        unfold F
        refine (Finset.card_union_le _ _).trans ?_
        have h₂ := countFactors 2 m (by decide) (by decide) hl
        have h₃ := countFactors 3 m (by decide) (by decide) hl
        have h₅ := countFactors 5 m (by decide) (by decide) hl
        have := Finset.card_union_le (2^m - 1 : ℕ).primeFactors (3^m - 1 : ℕ).primeFactors
        omega
      _ = 36 * N^96 := by rw [Nat.card_Icc]; simp [M]; ring
      _ ≤ N^3 * N^96 := by
        exact Nat.mul_le_mul_right _ (le_trans (by decide : 36 ≤ 36^3)
          (Nat.pow_le_pow_left hN.le _))
      _ = N^99 := (pow_add N 3 96).symm
  · intro p hp m hm hu h
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, hu⟩, ?_⟩
    simp only [F, Finset.mem_union]
    rcases h with h | h | h
    · exact .inl (.inl (inFactors 2 m p (by decide) hm hp (by simpa using h)))
    · exact .inl (.inr (inFactors 3 m p (by decide) hm hp (by simpa using h)))
    · exact .inr (inFactors 5 m p (by decide) hm hp (by simpa using h))
