import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R4_H2_R2

open OMA.R_Erdos1052_erdos_1052_R8_H2_R4

/-- The remaining arithmetic problem is to bound the exponent of two alone. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → padicValNat 2 n ≤ B


/-- Elementary Archimedean estimate. For fixed k the upper envelope
(1 + 1/M)^k tends to one as M increases. -/
def H2 : Prop :=
  ∀ (k : ℕ) (r : ℚ), 1 < r → ∃ M : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ),
    s.card ≤ k → (∀ i ∈ s, M < f i) → (∏ i ∈ s, (1 + (f i : ℚ)⁻¹)) < r

/-- Repeatedly remove one bounded denominator, allowing repeated values. -/
lemma finite_products (h : H2) (k : ℕ) (r : ℚ) :
    {m : ℕ | ∃ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k ∧
      (∀ i ∈ s, 0 < f i) ∧ (∏ i ∈ s, (1 + (f i : ℚ)⁻¹)) = r ∧
      (∏ i ∈ s, f i) = m}.Finite := by
  induction k generalizing r with
  | zero =>
    refine (Set.finite_singleton 1).subset ?_
    rintro m ⟨s, f, hs, _, _, rfl⟩
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
  | succ k ih =>
    by_cases hr : 1 < r
    · obtain ⟨M, hM⟩ := h (k + 1) r hr
      refine ((Set.finite_Iic M).biUnion fun x _ =>
        (ih (r / (1 + (x : ℚ)⁻¹))).image (fun y => x * y)).subset ?_
      rintro m ⟨s, f, hs, hp, he, rfl⟩
      have hex : ∃ i ∈ s, f i ≤ M := by
        by_contra! hn
        exact (hM s f hs hn).ne he
      obtain ⟨i, hi, hle⟩ := hex
      refine Set.mem_biUnion hle ?_
      refine ⟨∏ j ∈ s.erase i, f j, ⟨s.erase i, f, ?_, ?_, ?_, rfl⟩,
        Finset.mul_prod_erase s f hi⟩
      · rw [Finset.card_erase_of_mem hi]
        omega
      · exact fun j hj => hp j (Finset.mem_of_mem_erase hj)
      · have hz : 0 < (1 + (f i : ℚ)⁻¹) := by positivity
        rw [eq_div_iff hz.ne', mul_comm, ← he]
        exact Finset.mul_prod_erase s (fun j => (1 + (f j : ℚ)⁻¹)) hi
    · refine (Set.finite_singleton 1).subset ?_
      rintro m ⟨s, f, _, hp, he, rfl⟩
      rcases s.eq_empty_or_nonempty with hs | hs
      · simp [hs]
      · exfalso
        apply hr
        rw [← he]
        refine lt_of_eq_of_lt (Finset.prod_const_one (s := s) (M := ℚ)).symm ?_
        refine Finset.prod_lt_prod_of_nonempty (fun _ _ => zero_lt_one) ?_ hs
        intro i hi
        have := hp i hi
        exact lt_add_of_pos_right _ (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R4.H2 := by
  rintro ⟨B, hb⟩ h
  refine ((Set.finite_Iic B).biUnion fun a _ =>
    (finite_products h (a + 1) ((2 : ℚ) ^ (a + 1) / (2 ^ a + 1))).image
      (fun m => 2 ^ a * m)).subset ?_
  rintro n ⟨hn, ha, hd, hv, he⟩
  refine Set.mem_biUnion (show padicValNat 2 n ∈ Set.Iic B from hb n hn ha hd) ?_
  let s := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  refine ⟨∏ p ∈ s, f p, ⟨s, f, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [← hv]
    calc
      s.card = ∑ _p ∈ s, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        have ho := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne
        apply Nat.prime_two.factorization_pos_of_dvd (by omega)
        rw [← even_iff_two_dvd, add_comm]
        have hpow : Odd (p ^ n.factorization p) := ho.pow
        exact hpow.add_one
  · intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
  · simpa [s, f] using he
  · have ht := two_mem_primeFactors hn (by omega)
    change 2 ^ padicValNat 2 n * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) = n
    rw [padicValNat_two_eq_fac]
    exact (Finset.mul_prod_erase n.primeFactors f ht).trans (prod_primeFactors_eq_self hn.2)

end OMA.R_Erdos1052_erdos_1052_R8_H2_R4_H2_R2
