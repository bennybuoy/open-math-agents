import OMAReductions.R_Erdos873_erdos_873_R4

/-!
A finite divisor packing reduction. Splitting starts modulo the window length
makes the value intervals disjoint. Each interval contains many divisors of
its own witness integer. The packing estimate involves no infinite sequence.
The dyadic interpolation below is adapted from the parent reduction.
-/

namespace OMA.R_Erdos873_erdos_873_R4_H1_R1

open Finset Filter
open scoped Classical
open OMA.R_Erdos873_erdos_873_R4

/-- A bound for separated subsets costs at most a factor k for arbitrary starts. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (k B : ℕ), 0 < k →
    (∀ T : Finset ℕ, T ⊆ S → (∀ i ∈ T, ∀ j ∈ T, i < j → i + k ≤ j) →
      T.card ≤ B) → S.card ≤ k * B

theorem H1_holds : H1 := by
  intro S k B hk h
  let f := fun r : ℕ => S.filter (fun i => i % k = r)
  have sub : S ⊆ (range k).biUnion f := by
    intro i hi
    exact mem_biUnion.mpr ⟨i % k, mem_range.mpr (Nat.mod_lt i hk), mem_filter.mpr ⟨hi,rfl⟩⟩
  calc
    _ ≤ ((range k).biUnion f).card := card_le_card sub
    _ ≤ ∑ r ∈ range k, (f r).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range k, B := by
      apply sum_le_sum
      intro r _
      apply h _ (filter_subset _ _)
      intro i hi j hj hij
      have ei := (mem_filter.mp hi).2
      have ej := (mem_filter.mp hj).2
      have di := Nat.mod_add_div i k
      have dj := Nat.mod_add_div j k
      have lt : k * (i / k) < k * (j / k) := by omega
      have q : i / k < j / k := lt_of_mul_lt_mul_left lt (Nat.zero_le _)
      have step := Nat.mul_le_mul_left k q
      rw [Nat.mul_succ] at step
      omega
    _ = _ := by simp

/-- Pack disjoint ordered intervals, each containing k distinct divisors
of some positive integer below the dyadic cutoff. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (T : Finset ℕ) (l u : ℕ → ℕ),
      (∀ i ∈ T, ∀ j ∈ T, i < j → u i < l j) →
      (∀ i ∈ T, ∃ n : ℕ, 0 < n ∧ n < 2 ^ m ∧
        k ≤ ((Icc (l i) (u i)).filter (fun x => x ∣ n)).card) →
      (T.card : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ (1 / (d : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R4.H1 := by
  intro sep pack a ε hε ha0 ha _
  have hmono : StrictMono a := ha
  have ha_ge : ∀ t : ℕ, t + 1 ≤ a t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have : a t < a (t + 1) := hmono (Nat.lt_succ_self t)
      omega
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => by have := ha_ge t; omega
  let d : ℕ := ⌈4 / ε⌉₊ + 1
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ ε / 4 := by
    have h1 : 4 / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 / ε⌉₊ ≤ d by omega))
    rw [div_le_iff₀ hdpos]
    have h2' := (div_le_iff₀ hε).mp h1
    linarith
  obtain ⟨k0, hk0, hp⟩ := pack d hd1
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hp
  let M : ℕ := max M0 ((k0 + 1) ^ d + 1)
  have hM1 : 1 ≤ M := by have := le_max_right M0 ((k0 + 1) ^ d + 1); omega
  let k : ℕ := max k0 (2 ^ M)
  have hk_ge_k0 : k0 ≤ k := le_max_left k0 (2 ^ M)
  have hk_ge_2M : 2 ^ M ≤ k := le_max_right k0 (2 ^ M)
  have hk_pos : 0 < k := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) M) hk_ge_2M
  have hlcm_ne0 : ∀ r i : ℕ, (Finset.range r).lcm (fun j => a (i + j)) ≠ 0 := by
    intro r i
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (ha_pos (i + j)).ne'
  refine ⟨k, fun X hX => ?_⟩
  have hXpow_pos : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  by_cases hXle : X ≤ ((2 ^ M : ℕ) : ℝ)
  · have hemp : {i : ℕ | (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hdvd : a (i + (k - 1)) ∣ (Finset.range k).lcm (fun j => a (i + j)) :=
        Finset.dvd_lcm hmem
      have hle_nat : a (i + (k - 1)) ≤ (Finset.range k).lcm (fun j => a (i + j)) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 k i)) hdvd
      have h2M_le : 2 ^ M ≤ (Finset.range k).lcm (fun j => a (i + j)) := by
        have := ha_ge (i + (k - 1))
        omega
      exact hXle.trans (by exact_mod_cast h2M_le)
    unfold Erdos873.F
    rw [hemp, Set.encard_empty]
    have h0 : ((0 : ℕ∞) : EReal) = ((0 : ℝ) : EReal) := by simp
    rw [h0]
    exact EReal.coe_lt_coe_iff.mpr hXpow_pos
  · push Not at hXle
    let n : ℕ := ⌊X⌋₊
    have h2M_le_n : 2 ^ M ≤ n := Nat.le_floor hXle.le
    let m : ℕ := Nat.log 2 n
    have hMm : M ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) h2M_le_n
    have hm1 : 1 ≤ m := le_trans hM1 hMm
    have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) M) h2M_le_n
    have h2m_le_n : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h2m_le_X : ((2 ^ m : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast h2m_le_n) (Nat.floor_le hX.le)
    have hX_lt : X < ((2 ^ (m + 1) : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one X) (by exact_mod_cast hn_lt)
    let S : Finset ℕ := (Finset.range (2 ^ (m + 1))).filter (fun i =>
      (Finset.range k0).lcm (fun j => a (i + j)) < 2 ^ (m + 1))
    have hsub : {i : ℕ | (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X} ⊆ (S : Set ℕ) := by
      intro i hi
      have hlt_R : (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) :=
        lt_trans hi hX_lt
      have hlt_N : (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ (m + 1) := by
        exact_mod_cast hlt_R
      have hi_lt : i < 2 ^ (m + 1) := by
        have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk_pos
        have hdvd0 : a (i + 0) ∣ (Finset.range k).lcm (fun j => a (i + j)) := Finset.dvd_lcm h0mem
        have hle0 := Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 k i)) hdvd0
        have := ha_ge i
        simp only [add_zero] at hle0
        omega
      have hk0_le : (Finset.range k0).lcm (fun j => a (i + j)) ≤
          (Finset.range k).lcm (fun j => a (i + j)) := by
        have hdvd : (Finset.range k0).lcm (fun j => a (i + j)) ∣
            (Finset.range k).lcm (fun j => a (i + j)) :=
          Finset.lcm_dvd fun j hj => Finset.dvd_lcm (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hk_ge_k0))
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 k i)) hdvd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, lt_of_le_of_lt hk0_le hlt_N⟩)
    let Y := ((2 ^ (m + 1) : ℕ) : ℝ) ^ (1 / (d : ℝ))
    have bound : S.card ≤ k0 * ⌊Y⌋₊ := by
      apply sep S k0 _ hk0
      intro T hT hsep
      apply Nat.le_floor
      apply le_of_lt
      apply hM0 (m+1) (by have := le_max_left M0 ((k0 + 1) ^ d + 1); omega) T
        (fun i => a i) (fun i => a (i + (k0 - 1)))
      · intro i hi j hj hij
        apply ha
        have := hsep i hi j hj hij
        omega
      intro i hi
      refine ⟨(range k0).lcm (fun j => a (i+j)), Nat.pos_of_ne_zero (hlcm_ne0 k0 i),
        (mem_filter.mp (hT hi)).2, ?_⟩
      let f := fun j : ℕ => a (i+j)
      have inj : Function.Injective f := fun x y e => Nat.add_left_cancel (ha.injective e)
      apply le_trans (b := ((range k0).image f).card)
      · rw [card_image_of_injective _ inj, card_range]
      apply card_le_card
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.monotone (Nat.le_add_right _ _),
        ha.monotone (Nat.add_le_add_left (by omega) _)⟩, dvd_lcm hj⟩
    have hScard_lt : (S.card : ℝ) < Y * Y := by
      have small : (k0 : ℝ) < Y := by
        exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k0)
          (cast_le_root (C := k0 + 1) (N := 2 ^ (m+1)) hd1 (by
            have := le_max_right M0 ((k0 + 1) ^ d + 1)
            have := Nat.lt_two_pow_self (n := m+1)
            omega))
      calc
        _ ≤ (k0 : ℝ) * (⌊Y⌋₊ : ℝ) := by exact_mod_cast bound
        _ ≤ (k0 : ℝ) * Y := mul_le_mul_of_nonneg_left (Nat.floor_le (((Nat.cast_nonneg _).trans_lt small).le)) (by positivity)
        _ < _ := mul_lt_mul_of_pos_right small ((Nat.cast_nonneg _).trans_lt small)
    have hpow_le : ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ X ^ ε := by
      have h1 : ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) =
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) / (d : ℝ))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2' : ((2 ^ m : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ ((m : ℝ) * ε) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) / (d : ℝ)) ≤ (m : ℝ) * ε := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
        rw [show (2 : ℝ) / d = 2 * (1 / (d : ℝ)) by ring]
        nlinarith [div_nonneg zero_le_one hdpos.le, mul_le_mul_of_nonneg_left h1d_le (Nat.cast_nonneg m)]
      have h3 : ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ ((2 ^ m : ℕ) : ℝ) ^ ε := by
        rw [h1, h2']
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      exact h3.trans (Real.rpow_le_rpow (by positivity) h2m_le_X hε.le)
    have hy2 : Y * Y = ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      unfold Y
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [hy2] at hScard_lt
    have hlt_real : (S.card : ℝ) < X ^ ε := lt_of_lt_of_le hScard_lt hpow_le
    have hF_le : Erdos873.F a X k ≤ (S.card : ℕ∞) := by
      unfold Erdos873.F
      calc {i : ℕ | (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X}.encard
          ≤ (S : Set ℕ).encard := Set.encard_le_encard hsub
        _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    have hF_ne_top : Erdos873.F a X k ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top S.card) hF_le
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hF_ne_top
    rw [← hr] at hF_le ⊢
    have hr_le : r ≤ S.card := Nat.cast_le.mp hF_le
    have hr_lt : (r : ℝ) < X ^ ε := lt_of_le_of_lt (by exact_mod_cast hr_le) hlt_real
    change ((r : ℝ) : EReal) < ((X ^ ε : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr hr_lt



end OMA.R_Erdos873_erdos_873_R4_H1_R1
