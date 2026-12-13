import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R6

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R6_H2_R1

open Finset

/-- Fixed length multiplicative Egyptian fractions. Sorting the entries gives an
antichain under coordinatewise comparison, so Dickson's lemma applies. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ), S.card ≤ k →
    (∀ i ∈ S, 0 < f i) →
    ∏ i ∈ S, (1 + f i) = 2 * ∏ i ∈ S, f i →
    ∏ i ∈ S, f i ≤ B

/-- Control only the exponent at the distinguished odd prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ 3 ≤ padicValNat 2 n ∧ 3 ∣ n ∧
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) → 1 + 3 ^ n.factorization 3 ∣ 2 * n →
    padicValNat 3 n ≤ A

/-- At bounded ternary valuation, control the number of components
congruent to one, including the binary component when its exponent is even. -/
def H3 : Prop :=
  ∀ A : ℕ, ∃ C : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ 3 ≤ padicValNat 2 n ∧ 3 ∣ n ∧
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) → padicValNat 3 n ≤ A →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 1)).card ≤ C

lemma support_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.primeFactors.card ≤
      (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 1)).card +
      padicValNat 3 n + 1 := by
  let S := n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 1)
  let T := n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 2)
  have hd : 3 ^ T.card ∣ 2 * n := by
    have h : ∀ p ∈ T, 3 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hm := (mem_filter.mp hp).2
      omega
    rw [← he, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ h).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  have hpos : 0 < n := hn.2
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht : T.card ≤ padicValNat 3 (2 * n) :=
    (padicValNat_dvd_iff_le (p := 3) (by omega : 2 * n ≠ 0)).mp hd
  rw [padicValNat.mul (by norm_num) hpos.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at ht
  have hsub : n.primeFactors ⊆ insert 3 (S ∪ T) := by
    intro p hp
    by_cases h : p = 3
    · exact mem_insert.mpr (.inl h)
    have hz : p ^ n.factorization p % 3 ≠ 0 := by
      intro hz
      have hd' := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz)
      exact h ((Nat.prime_of_mem_primeFactors hp).dvd_iff_eq Nat.prime_three.ne_one |>.mp hd')
    apply mem_insert.mpr
    right
    simp only [S, T, mem_union, mem_filter, hp, true_and]
    omega
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add (le_trans (card_union_le S T) (Nat.add_le_add le_rfl ht)) le_rfl))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R6.H2 := by
  rintro hlen ⟨A, ha⟩ hc
  obtain ⟨C, hC⟩ := hc A
  obtain ⟨B, hB⟩ := hlen (C + A + 1)
  refine ⟨B, ?_⟩
  intro n hn htwo hthree hfour he hb hd
  have h : (Erdos1052.IsUnitaryPerfect n ∧ 3 ≤ padicValNat 2 n ∧ 3 ∣ n ∧
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) := ⟨hn, htwo, hthree, hfour⟩
  have hv := ha n h hd
  have hs := hC n h hv hb
  have hk := support_le hn he
  have hp : ∀ p ∈ n.primeFactors, 0 < p ^ n.factorization p :=
    fun p hm => pow_pos (Nat.prime_of_mem_primeFactors hm).pos _
  have hprod := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne'
  have hbound := hB n.primeFactors (fun p => p ^ n.factorization p)
    (by omega) hp (by rw [hprod]; exact he)
  exact le_trans (Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
    (fun p hm _ => hp p hm)) hbound

end OMA.R_Erdos1052_erdos_1052_R2_H1_R6_H2_R1
