import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1

/-! A positive upper density sieve for cofactors. One high digit handles smoothness
and simple prime factors simultaneously. Repeated factors can then be treated by
a square-divisor tail and a finite collection of single-base density estimates. -/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R2

open Filter

/-- The simultaneous sieve problem. Only the presence of a high digit matters,
even for prime powers. No restriction on the size of the prime is imposed above. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k + 1 < n ∧
      ((2 * k).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
        0 < ((Nat.digits p ((n - i) / p)).filter (fun d => p / 2 < d)).length

/-- Fixed-base exception density. For a fixed odd prime the valuation has a
geometric tail, while the number of high digits grows in probability. -/
def H2 : Prop :=
  ∀ k p : ℕ, p.Prime → 2 * k < p → 1 ≤ k → ∀ D : ℕ,
    ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, D * E.card ≤ N ∧
      ∀ n < N, k + 1 < n → ∀ i ≤ k, ((Nat.digits p n).filter (fun d => p / 2 < d)).length < (n - i).factorization p → n ∈ E

/-- Elementary square-divisor tail, obtainable by summing N / m² over m > B
for each of the finitely many shifts. -/
def H3 : Prop :=
  ∀ k D : ℕ, ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, D * E.card ≤ N ∧
    ∀ n < N, k + 1 < n → ∀ i ≤ k, ∀ m > B, m ^ 2 ∣ n - i → n ∈ E

lemma finite_exceptions (h : H2) (k : ℕ) (hk : 1 ≤ k) (B D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, D * E.card ≤ N ∧
      ∀ n < N, k + 1 < n → ∀ i ≤ k, ∀ p ≤ B, Nat.Prime p → 2 * k < p →
        ((Nat.digits p n).filter (fun d => p / 2 < d)).length < (n - i).factorization p → n ∈ E := by
  induction B generalizing D with
  | zero =>
    filter_upwards with N
    refine ⟨∅, by simp, ?_⟩
    intro n hn hn' i hi p hp hpr hbig
    omega
  | succ B ih =>
    by_cases hgood : Nat.Prime (B + 1) ∧ 2 * k < B + 1
    · filter_upwards [ih (2 * D), h k (B+1) hgood.1 hgood.2 hk (2 * D)] with N ha hb
      obtain ⟨A, ha, fa⟩ := ha
      obtain ⟨T, hb, fb⟩ := hb
      refine ⟨A ∪ T, ?_, ?_⟩
      · have hu := Nat.mul_le_mul_left D (Finset.card_union_le A T)
        rw [Nat.mul_add] at hu
        rw [Nat.mul_assoc] at ha hb
        omega
      intro n hn hn' i hi p hp hpr hbig hbad
      rcases Nat.eq_or_lt_of_le hp with rfl | hl
      · exact Finset.mem_union_right _ (fb n hn hn' i hi hbad)
      · exact Finset.mem_union_left _ (fa n hn hn' i hi p (by omega) hpr hbig hbad)
    · filter_upwards [ih D] with N ha
      obtain ⟨A, ha, fa⟩ := ha
      refine ⟨A, ha, ?_⟩
      intro n hn hn' i hi p hp hpr hbig hbad
      have hne : p ≠ B + 1 := by rintro rfl; exact hgood ⟨hpr, hbig⟩
      exact fa n hn hn' i hi p (by omega) hpr hbig hbad

lemma cofactor (n i p : ℕ) (hi : i < n) (hip : i < p) (hp : p.Prime)
    (hd : p ∣ n - i) (hh : 0 < ((Nat.digits p ((n - i) / p)).filter (fun d => p / 2 < d)).length) :
    p ≤ Nat.sqrt (2 * n) ∧ 0 < ((Nat.digits p n).filter (fun d => p / 2 < d)).length := by
  let q := (n - i) / p
  have he : i + p * q = n := by
    unfold q
    rw [Nat.mul_div_cancel' hd]
    omega
  have hq : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    omega
  change 0 < ((Nat.digits p q).filter (fun d => p / 2 < d)).length at hh
  have ht : p / 2 < q := by
    by_contra! hl
    have hlt : q < p := by omega
    simp [Nat.digits_of_lt p q hq hlt, Nat.not_lt.mpr hl] at hh
  constructor
  · apply Nat.le_sqrt.mpr
    have hm := Nat.mul_le_mul_left p (show p ≤ 2 * q by omega)
    nlinarith
  · rw [← he, Nat.digits_add p hp.one_lt i q hip (.inr hq), List.filter_cons]
    split <;> simp_all only [List.length_cons] <;> omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R11_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨C, hc⟩ := h1 k hk
  obtain ⟨B, hb⟩ := h3 k (2 * C)
  obtain ⟨M, hm⟩ := eventually_atTop.1 (hb.and (finite_exceptions h2 k hk B (2 * C)))
  obtain ⟨N, hn, S, hs, fs⟩ := hc M
  obtain ⟨⟨A, ha, fa⟩, ⟨T, ht, ft⟩⟩ := hm N hn
  have hns : ¬ S ⊆ A ∪ T := by
    intro hsub
    have hu := Nat.mul_le_mul_left C ((Finset.card_le_card hsub).trans (Finset.card_union_le A T))
    rw [Nat.mul_add] at hu
    rw [Nat.mul_assoc] at ha ht
    omega
  obtain ⟨n, hmem, hout⟩ := Finset.not_subset.mp hns
  simp only [Finset.mem_union, not_or] at hout
  obtain ⟨hnN, hkn, hd, hf⟩ := fs n hmem
  refine ⟨n, hkn, hd, ?_, ?_⟩
  · intro i hi p hp hdv
    by_cases hl : 2 * k < p
    · exact (cofactor n i p (by omega) (by omega) hp hdv (hf i hi p hp hl hdv)).1
    open OMA.R_Erdos396_erdos_396_R11_H2_R1 in
      exact le_trans (by omega : p ≤ 2 * k)
        (two_mul_sq_lt_of_factorial_pow_dvd hkn (factorial_pow_dvd_of_two_mul hk hd)).2
  · intro p hp hl _ i hi hdv
    change (n - i).factorization p ≤ ((Nat.digits p n).filter (fun d => p / 2 < d)).length
    by_contra! hbad
    by_cases hpb : p ≤ B
    · exact hout.2 (ft n hnN hkn i hi p hpb hp hl hbad)
    have hh := (cofactor n i p (by omega) (by omega) hp hdv (hf i hi p hp hl hdv)).2
    exact hout.1 (fa n hnN hkn i hi p (by omega)
      ((hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).2 (by omega)))

end OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R2
