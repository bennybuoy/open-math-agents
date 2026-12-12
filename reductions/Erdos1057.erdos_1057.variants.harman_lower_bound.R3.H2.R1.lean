import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3

namespace OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1

open Finset Filter
open scoped Classical

/-- Count primes of the form `d * k + 1` over divisors of a squarefree modulus
and all coprime multipliers up to `B`. A prime can contribute for several
multipliers. The extra term in the average pays for discarding factors of `L`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (L D b n t A B : ℕ),
    0 < L ∧ Squarefree L ∧ 0 < D ∧
    (∀ q : ℕ, q.Prime → q ∣ L → q - 1 ∣ D) ∧
    (D : ℝ) * (1 + Real.log L) ≤ (n + 1 : ℝ) ∧
    0 < b ∧ b ^ t ≤ 2 ^ m ∧ n + 2 ≤ t ∧
    (2 : ℝ) ^ ((m : ℝ) * 0.3389) ≤ (A : ℝ) ^ (t - n) ∧
    0 < B ∧
    let K := (Icc 1 B).filter (fun k => Nat.Coprime k L)
    K.card * (t + A * t + L.primeFactors.card) ≤
      ∑ d ∈ L.divisors, ∑ k ∈ K, if (d * k + 1).Prime ∧ d * k + 1 ≤ b then 1 else 0

/-- Squarefree CRT estimate, via Fermat at each prime factor and
the bound on the number of units by the modulus. -/
def H2 : Prop :=
  ∀ L D : ℕ, 0 < L → Squarefree L → 0 < D →
    (∀ q : ℕ, q.Prime → q ∣ L → q - 1 ∣ D) →
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤
      (D : ℝ) * (1 + Real.log L)

/-- The ratio of consecutive binomial coefficients is at least `A` up to level `t`. -/
lemma growth (N A n t : ℕ) (hn : n ≤ t) (h : t + A * t ≤ N) :
    A ^ (t - n) * N.choose n ≤ N.choose t := by
  induction t, hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    change j + 1 + A * (j + 1) ≤ N at h
    have hm : A * j ≤ A * (j + 1) := Nat.mul_le_mul_left _ (by omega)
    have step : A * N.choose j ≤ N.choose (j + 1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [Nat.choose_succ_right_eq, mul_comm A, mul_assoc]
      have bound : A * (j + 1) ≤ N - j := by omega
      exact Nat.mul_le_mul_left _ bound
    rw [Nat.succ_sub hj, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left A (ih (by omega))).trans step

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3.H2 := by
  intro avg crt
  filter_upwards [avg] with m hm
  obtain ⟨L,D,b,n,t,A,B,hL,sq,hD,fac,bd,hb,size,gap,rate,hB,total⟩ := hm
  let K := (Icc 1 B).filter (fun k => Nat.Coprime k L)
  have ne : K.Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hB⟩, by simp⟩⟩
  change K.card * (t + A * t + L.primeFactors.card) ≤
    ∑ d ∈ L.divisors, ∑ k ∈ K, if (d * k + 1).Prime ∧ d * k + 1 ≤ b then 1 else 0 at total
  rw [Finset.sum_comm] at total
  have av : (∑ _k ∈ K, (t + A * t + L.primeFactors.card)) ≤
      ∑ k ∈ K, ∑ d ∈ L.divisors, if (d * k + 1).Prime ∧ d * k + 1 ≤ b then 1 else 0 := by
    simpa using total
  obtain ⟨k,hk,count⟩ := Finset.exists_le_of_sum_le ne av
  obtain ⟨interval,cop⟩ := mem_filter.mp hk
  have pos : 0 < k := (mem_Icc.mp interval).1
  let S := L.divisors.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ b)
  let Q := S.image (fun d => d * k + 1)
  have raw : t + A * t + L.primeFactors.card ≤ Q.card := by
    have inj : Set.InjOn (fun d : ℕ => d * k + 1) ↑S := by
      intro x _ y _ e
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel e)
    unfold Q
    rw [Finset.card_image_of_injOn inj]
    simpa [S, Finset.sum_boole] using count
  let P := Q \ L.primeFactors
  have card : t + A * t ≤ P.card :=
    (Nat.le_sub_of_add_le raw).trans (Finset.le_card_sdiff L.primeFactors Q)
  refine ⟨k,L,b,n,t,P,hL,hb,cop,gap,by omega,by exact_mod_cast size,?_,
    (crt L D hL sq hD fac).trans bd,?_⟩
  · intro p hp
    obtain ⟨hq,excluded⟩ := mem_sdiff.mp hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨div,pr,small⟩ := Finset.mem_filter.mp hd
    have dl := (Nat.mem_divisors.mp div).1
    refine ⟨pr,small,?_,by simp,?_⟩
    · intro bad
      have dk := (pr.dvd_mul.mp bad).resolve_right
        (fun dvd => excluded (Nat.mem_primeFactors.mpr ⟨pr, dvd, hL.ne'⟩))
      exact pr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dk d)).mpr (dvd_refl (d * k + 1)))
    · rw [Nat.add_sub_cancel, mul_comm d]
      exact Nat.mul_dvd_mul_left k dl
  · apply (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans
    exact_mod_cast growth P.card A n t (by omega) card

end OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1
