import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H3_R2

open Finset OMA.R_Erdos1052_erdos_1052_R7_H2_R2

/-- A convergent product estimate for repeated prime powers. -/
def H1 : Prop :=
  ∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441

/-- For large valuations, bound the reciprocal sum over those odd primes
occurring once whose successors have no odd prime divisor occurring once. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    B < padicValNat 2 n →
    let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
    (∑ p ∈ S.filter (fun p => ¬ ∃ q ∈ S, q ∣ 1 + p), (1 : ℚ) / p) ≤ 3 / 20

lemma unique_source {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)))
    (hr : r ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)))
    (hq : q ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)))
    (hd : q ∣ 1 + p) (he : q ∣ 1 + r) : p = r := by
  by_contra hne
  obtain ⟨hp', _, ep⟩ := mem_filter.mp hp
  obtain ⟨hr', _, er⟩ := mem_filter.mp hr
  obtain ⟨hq', hq2, eq⟩ := mem_filter.mp hq
  have qp := Nat.prime_of_mem_primeFactors hq'
  have hd2 : q ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← mul_prod_erase _ _ hp', ep, pow_one, sq]
    apply mul_dvd_mul hd
    have h := dvd_prod_of_mem (fun i : ℕ => 1 + i ^ n.factorization i)
      (mem_erase.mpr ⟨Ne.symm hne, hr'⟩ : r ∈ n.primeFactors.erase p)
    rw [er, pow_one] at h
    exact he.trans h
  have hc : Nat.Coprime q 2 := (Nat.coprime_primes qp Nat.prime_two).mpr hq2
  have h := (qp.pow_dvd_iff_le_factorization (show n ≠ 0 from hn.2.ne')).mp
    ((hc.pow_left 2).dvd_of_dvd_mul_left hd2)
  omega

/-- Choose one single divisor q of each non-root successor p+1.
Uniqueness makes the assignment injective, and p ≥ 2q-1 gives 1/p ≤ 3/(5q). -/
lemma mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)), 7 ≤ p ∧ p % 6 = 1)
    (hb : (∑ p ∈ (((n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1))).filter fun p => ¬ ∃ q ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)), q ∣ 1 + p), (1 : ℚ) / p) ≤ 3 / 20) :
    (∑ p ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)), (1 : ℚ) / p) ≤ 3 / 8 := by
  classical
  let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
  let R := S.filter fun p => ¬ ∃ q ∈ S, q ∣ 1 + p
  let T := S \ R
  have sub : T ⊆ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)) := sdiff_subset
  have hex : ∀ p ∈ T, ∃ q ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)), q ∣ 1 + p := by
    intro p hp
    by_contra h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sub hp, h⟩)
  choose! f hf hdiv using hex
  have inj : Set.InjOn f T := by
    intro p hp r hr h
    exact unique_source hn (sub hp) (sub hr) (hf p hp) (hdiv p hp)
      (by rw [h]; exact hdiv r hr)
  have hle : (∑ p ∈ T, (1 : ℚ) / p) ≤
      3 / 5 * ∑ q ∈ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)), (1 : ℚ) / q := by
    calc
      _ ≤ ∑ p ∈ T, 3 / 5 * ((1 : ℚ) / f p) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp7, hpm⟩ := hs p (sub hp)
        obtain ⟨hq7, hqm⟩ := hs (f p) (hf p hp)
        obtain ⟨k, hk⟩ := hdiv p hp
        have hk2 : 2 ≤ k := by
          by_contra! h
          interval_cases k <;> simp at hk <;> omega
        have hnat : 5 * f p ≤ 3 * p := by
          have := Nat.mul_le_mul_left (f p) hk2
          omega
        have hp0 : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
        have hq0 : (0 : ℚ) < f p := by exact_mod_cast (by omega : 0 < f p)
        have hrat : 5 * (f p : ℚ) ≤ 3 * p := by exact_mod_cast hnat
        field_simp
        linarith
      _ = 3 / 5 * ∑ q ∈ T.image f, (1 : ℚ) / q := by rw [sum_image inj, mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
          (fun _ _ _ => by positivity)
  have hsplit := sum_sdiff (show R ⊆ S from filter_subset _ _)
    (f := fun p : ℕ => (1 : ℚ) / p)
  unfold T R S at hle
  unfold R S at hsplit
  linarith

lemma product_bound (S : Finset ℕ) :
    (1 - ∑ p ∈ S, (1 : ℚ) / p) * (∏ p ∈ S, (1 + (1 : ℚ) / p)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, ← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
    have h : 0 ≤ ∑ p ∈ S, (1 : ℚ) / p := sum_nonneg fun _ _ => by positivity
    linarith [sq_nonneg ((1 : ℚ) / a), mul_nonneg h (show (0 : ℚ) ≤ 1 / a by positivity)]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R2.H3 := by
  rintro h1 ⟨B, h2⟩
  refine ⟨B, ?_⟩
  intro n hn _ h3dvd _ ha16 _ _ hs hr
  by_contra! hgt
  have hm := mass hn hs (h2 n hn h3dvd hgt)
  have hpos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
  have hdisj_SR : Disjoint S₁ R₂ := by
    rw [Finset.disjoint_left]
    intro p h1p h2p
    have e1 := (Finset.mem_filter.mp h1p).2.2
    have e2 := (Finset.mem_filter.mp h2p).2.2
    omega
  have hunion_SR : S₁ ∪ R₂ = n.primeFactors.erase 2 := by
    ext p
    simp only [S₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hpf, hp2, _⟩ | ⟨hpf, hp2, _⟩) <;> exact ⟨hp2, hpf⟩
    · rintro ⟨hp2, hpf⟩
      obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
      have he1 : 1 ≤ n.factorization p := hpP.factorization_pos_of_dvd hpos.ne' hpn
      by_cases he_eq1 : n.factorization p = 1
      · exact Or.inl ⟨hpf, hp2, he_eq1⟩
      · exact Or.inr ⟨hpf, hp2, by omega⟩
  have heul := rational_unitary_euler hn
  rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
    ← hunion_SR, Finset.prod_union hdisj_SR] at heul
  have hS₁_pow1 :
      ∏ p ∈ S₁, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS₁_pow1, hfac2] at heul
  have hR₂_le : ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) ≤ 520 / 441 :=
    h1 R₂ (fun q => n.factorization q) fun q hq =>
      ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1,
       (hr q hq).1, (Finset.mem_filter.mp hq).2.2⟩
  have hS₁_nn : 0 ≤ ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  change (∑ p ∈ S₁, (1 : ℚ) / p) ≤ 3 / 8 at hm
  have hS : (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) ≤ 8 / 5 := by
    linarith [product_bound S₁, mul_le_mul_of_nonneg_right hm hS₁_nn]
  have ha6 : 6 ≤ padicValNat 2 n := by omega
  have h64_le : (64 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by
    exact_mod_cast ((show 64 = 2 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) ha6)
  have h2_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 65 / 64 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 64) h64_le
    linarith
  have hR₂_nn : 0 ≤ ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) :=
    Finset.prod_nonneg fun q _ => by positivity
  have h := mul_le_mul h2_le (mul_le_mul hS hR₂_le hR₂_nn (by norm_num))
    (mul_nonneg hS₁_nn hR₂_nn) (by norm_num)
  rw [heul] at h
  norm_num at h

end OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H3_R2
