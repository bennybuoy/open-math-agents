import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R5

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R5_H3_R2

open Finset

/-- An analytic estimate independent of perfectness. The repeated odd factors
can be bounded by the product of 1 + 1/m² over odd m ≥ 5. -/
def H1 : Prop :=
  ∀ (S R : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, 7 ≤ p) →
    (∀ q ∈ R, (q = 2 ∧ 16 ≤ e q) ∨ (q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q)) →
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) *
      (∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))) = 2 →
    1 / 2 ≤ ∑ p ∈ S, 1 / (p : ℚ)

/-- Only configurations with substantial terminal mass even after removing
the two smallest Mersenne primes above 3 need to be controlled. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 0 →
    let S := (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 / 20 ≤ ∑ p ∈ (S.filter fun p => ¬ ∃ q ∈ S, q ∣ 1 + p) \ {7, 31}, 1 / (p : ℚ) →
    n.primeFactors.card ≤ K

lemma unique_source {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hr : r ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hq : q ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd : q ∣ 1 + p) (he : q ∣ 1 + r) : p = r := by
  obtain ⟨hp', _, ep⟩ := mem_filter.mp hp
  obtain ⟨hr', _, er⟩ := mem_filter.mp hr
  obtain ⟨hq', hq2, eq⟩ := mem_filter.mp hq
  have hQ := Nat.prime_of_mem_primeFactors hq'
  have hn0 : n ≠ 0 := hn.2.ne'
  by_contra h
  have hd2 : q ^ 2 ∣ 2 * n := by
    rw [← R_Erdos1052_erdos_1052_R8_H2_R5.prod_eq_two_mul hn,
      ← mul_prod_erase _ _ hp', sq]
    refine Nat.mul_dvd_mul (by simpa [ep] using hd) ?_
    exact dvd_trans (show q ∣ 1 + r ^ n.factorization r by simpa [er] using he)
      (dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) (mem_erase.mpr ⟨Ne.symm h, hr'⟩))
  have hh := (hQ.pow_dvd_iff_le_factorization (show 2 * n ≠ 0 by positivity)).mp hd2
  have hnd : ¬ q ∣ 2 := fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hQ Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, eq] at hh
  omega

lemma terminal_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : S = (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hs : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1)
    (hm : 1 / 2 ≤ ∑ p ∈ S, 1 / (p : ℚ)) :
    1 / 20 ≤ ∑ p ∈ (S.filter fun p => ¬ ∃ q ∈ S, q ∣ 1 + p) \ {7, 31}, 1 / (p : ℚ) := by
  classical
  let T := (S).filter fun p => ∃ q ∈ S, q ∣ 1 + p
  have ht : ∀ p ∈ T, ∃ q ∈ S, q ∣ 1 + p :=
    fun _ hp => (mem_filter.mp hp).2
  choose! f hf hd using ht
  have hi : Set.InjOn f T := by
    intro p hp r hr h
    subst S
    exact unique_source hn (mem_filter.mp hp).1 (mem_filter.mp hr).1 (hf p hp)
      (hd p hp) (h.symm ▸ hd r hr)
  have hb : (∑ p ∈ T, 1 / (p : ℚ)) ≤ 7 / 13 * ∑ q ∈ S, 1 / (q : ℚ) := by
    calc
      _ ≤ ∑ p ∈ T, 7 / 13 * (1 / (f p : ℚ)) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨a,b⟩ := hs p (mem_filter.mp hp).1
        obtain ⟨c,d⟩ := hs (f p) (hf p hp)
        have hlt : f p < 1 + p := lt_of_le_of_ne
          (Nat.le_of_dvd (by omega) (hd p hp)) (by omega)
        have hle : 2 * f p ≤ 1 + p := by
          obtain ⟨k,hk⟩ := hd p hp
          have hk2 : 2 ≤ k := by
            by_contra! hl
            interval_cases k <;> simp_all only [mul_zero, mul_one] <;> omega
          rw [hk, mul_comm]
          exact Nat.mul_le_mul_left _ hk2
        have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
        have hf0 : (0 : ℚ) < f p := by exact_mod_cast (show 0 < f p by omega)
        have hz : (13 : ℚ) * f p ≤ 7 * p := by
          exact_mod_cast (show 13 * f p ≤ 7 * p by omega)
        field_simp
        linarith
      _ = 7 / 13 * ∑ q ∈ T.image f, 1 / (q : ℚ) := by rw [sum_image hi, mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
          (fun _ _ _ => by positivity)
  have split : (∑ p ∈ T, 1 / (p : ℚ)) + (∑ p ∈ (S.filter fun p => ¬ ∃ q ∈ S, q ∣ 1 + p), 1 / (p : ℚ)) =
      ∑ p ∈ S, 1 / (p : ℚ) := sum_filter_add_sum_filter_not _ _ _
  have cut := sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => 1 / (p : ℚ))
    (show (S.filter fun p => ¬ ∃ q ∈ S, q ∣ 1 + p) ⊆ ((S.filter fun p => ¬ ∃ q ∈ S, q ∣ 1 + p) \ {7,31}) ∪ {7,31} by
      intro p hp
      simp only [mem_union, mem_sdiff]
      tauto) (fun _ _ _ => by positivity)
  rw [sum_union sdiff_disjoint] at cut
  have small : (∑ p ∈ ({7,31} : Finset ℕ), 1 / (p : ℚ)) = 38 / 217 := by
    rw [sum_insert (by decide), sum_singleton]
    norm_num
  rw [small] at cut
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R5.H3 := by
  rintro h1 ⟨K,h2⟩
  have fin := (Set.finite_Iic K).biUnion fun k _ =>
    R_Erdos1052_erdos_1052_R8_H2_R5.finite_card_primeFactors k
  obtain ⟨A,hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn h3 he ha _ _ hs hr
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn,rfl⟩, rfl⟩
  apply h2 n hn h3 ha he
  let S := (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1)
  apply terminal_mass hn S rfl hs
  apply h1 (S) (n.primeFactors \ S) n.factorization (fun p hp => (hs p hp).1)
  · intro q hq
    obtain ⟨hq',hns⟩ := mem_sdiff.mp hq
    by_cases h : q = 2
    · subst q
      exact Or.inl ⟨rfl, by rwa [Nat.factorization_def n Nat.prime_two]⟩
    have hQ := Nat.prime_of_mem_primeFactors hq'
    have hpos := hQ.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq')
    have hne : n.factorization q ≠ 1 := fun e => hns (mem_filter.mpr ⟨hq',h,e⟩)
    have hge : 2 ≤ n.factorization q := by omega
    exact Or.inr ⟨hQ, (hr q (mem_filter.mpr ⟨hq',h,hge⟩)).1,hge⟩
  · have heul := R_Erdos1052_erdos_1052_R8_H2_R5.rational_unitary_euler hn
    have sub : S ⊆ n.primeFactors := filter_subset _ _
    rw [← prod_sdiff sub, mul_comm] at heul
    refine Eq.trans (congrArg (fun x : ℚ => x * _) ?_) heul
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2.2, pow_one]

end OMA.R_Erdos1052_erdos_1052_R8_H2_R5_H3_R2
