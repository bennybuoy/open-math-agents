import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1

open Finset

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1_H2_R2

/-- Uniform prime progression lower bound with bounded exceptions. -/
def H1 : Prop :=
  ∃ (a : ℝ) (A K : ℕ), 0 < a ∧
    ∃ E : ℕ → Finset ℕ, (∀ X, (E X).card ≤ K ∧ ∀ b ∈ E X, 1 < b) ∧
      ∀ X d : ℕ, A ≤ X → 0 < d → d ^ 3 ≤ X → (∀ b ∈ E X, ¬ b ∣ d) →
        3 * a * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)) ≤ ((((Icc 1 X).filter fun k => (d * k + 1).Prime)).card : ℝ)

/-- Brun–Titchmarsh for the progression of step d*q. The cutoff keeps
log (X/q) at least log X / n, and the weight bounds d / φ(d). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (C : ℝ) (B : ℕ), 0 < C ∧
    ∀ X d q : ℕ, B ≤ X → 0 < d → d ^ 3 ≤ X → (∑ q ∈ d.primeFactors, (1 : ℝ) / q) ≤ 1 →
      q.Prime → q ^ n ≤ X ^ (n - 1) →
      (((((Icc 1 X).filter fun k => (d * k + 1).Prime)).filter fun k => q ∣ k).card : ℝ) ≤
        (1 / (q : ℝ)) * (C * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)))

/-- Large prime factor tail, independent of L. Switching to m = k/q
leaves m at most X^(1/n) and the simultaneous primes q and d*m*q+1,
a two-dimensional upper-bound sieve problem. -/
def H3 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ n T : ℕ, 2 ≤ n ∧
    ∀ X d : ℕ, T ≤ X → 0 < d → d ^ 3 ≤ X → (∑ q ∈ d.primeFactors, (1 : ℝ) / q) ≤ 1 →
      (((((Icc 1 X).filter fun k => (d * k + 1).Prime)).filter fun k =>
        ∃ q ∈ k.primeFactors, X ^ (n - 1) < q ^ n).card : ℝ) ≤ a * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1.H2 := by
  rintro ⟨a, A, K, ha, E, hE, lower⟩ small tail
  obtain ⟨n, T, hn, ht⟩ := tail a ha
  obtain ⟨C, B, hC, hs⟩ := small n hn
  refine ⟨a, min 1 (a / C), max 2 (max A (max B T)), K, ha, by positivity,
    le_max_left _ _, E, hE, ?_⟩
  intro X L D hX hL hw hD
  have hL0 : L ≠ 0 := by omega
  have hm : 0 ≤ ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)) := div_nonneg (by positivity) (Real.log_nonneg (by push_cast; linarith))
  calc
    _ = ∑ _d ∈ D, a * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)) := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd0, hdL, _, hdX, he⟩ := hD d hd
      have wd : (∑ q ∈ d.primeFactors, (1 : ℝ) / q) ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hdL hL0)
          (fun i _ _ => by positivity)).trans (hw.trans (min_le_left _ _))
      have lo := lower X d (by omega) hd0 hdX he
      have hi := ht X d (by omega) hd0 hdX wd
      let S := L.primeFactors.filter fun q => q ^ n ≤ X ^ (n - 1)
      let F := fun q : ℕ => (((Icc 1 X).filter fun k => (d * k + 1).Prime)).filter fun k => q ∣ k
      have mid : ((S.biUnion F).card : ℝ) ≤ a * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)) := by
        calc
          _ ≤ ∑ q ∈ S, ((F q).card : ℝ) := by exact_mod_cast card_biUnion_le
          _ ≤ ∑ q ∈ S, (1 / (q : ℝ)) * (C * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ))) := by
            apply sum_le_sum
            intro q hq
            obtain ⟨hp, hcut⟩ := mem_filter.mp hq
            exact hs X d q (by omega) hd0 hdX wd (Nat.prime_of_mem_primeFactors hp) hcut
          _ ≤ (a / C) * (C * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ))) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right
              ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun i _ _ => by positivity)).trans (hw.trans (min_le_right _ _))) (by positivity)
          _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
      let G := (Icc 1 X).filter fun k => Nat.Coprime k L ∧ (d * k + 1).Prime
      let U := (((Icc 1 X).filter fun k => (d * k + 1).Prime)).filter fun k => ∃ q ∈ k.primeFactors, X ^ (n - 1) < q ^ n
      have cover : ((Icc 1 X).filter fun k => (d * k + 1).Prime) ⊆ G ∪ U ∪ S.biUnion F := by
        intro k hk
        obtain ⟨hkI, hp⟩ := mem_filter.mp hk
        by_cases hc : Nat.Coprime k L
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hkI, hc, hp⟩))
        obtain ⟨q, hq, hqk, hqL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        rcases le_or_gt (q ^ n) (X ^ (n - 1)) with h | h
        · exact mem_union_right _ (mem_biUnion.mpr ⟨q,
            mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqL, hL0⟩, h⟩,
            mem_filter.mpr ⟨hk, hqk⟩⟩)
        · have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hkI).1
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
            ⟨hk, q, Nat.mem_primeFactors.mpr ⟨hq, hqk, hk0⟩, h⟩))
      have count : ((((Icc 1 X).filter fun k => (d * k + 1).Prime)).card : ℝ) ≤ G.card + (U.card : ℝ) + (S.biUnion F).card := by
        exact_mod_cast (card_le_card cover).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
      change (U.card : ℝ) ≤ _ at hi
      change _ ≤ (G.card : ℝ)
      linarith only [lo, hi, mid, count]

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1_H2_R2
