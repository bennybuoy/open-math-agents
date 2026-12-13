import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1

/-!
# Finite selection with a budget for saturated sums

Charge each remaining saturated sum to its largest summand. A deletion
in [1,n] can only be charged by a sum at most 2n. Thus finite selections
can tolerate errors measured at twice each prefix length. Compactness
removes the need for compatibility between selections at different scales.
-/

open Filter Set AdditiveCombinatorics
open OMA.R_Erdos40_erdos_40_variants_weaker_R1

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R2

/-- Find finite samples with enough surplus to pay for the saturated sums. -/
def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    ∃ C L : ℕ, ∀ N : ℕ, ∃ S : Set ℕ, S ⊆ A ∩ Iic N ∧
      ∀ n : ℕ, L ≤ n → n ≤ N →
        Real.sqrt (n : ℝ) + (C : ℝ) * (({m : ℕ | m ≤ 2*n ∧ sumRep S m = 2*g}).ncard : ℝ)
          ≤ (C : ℝ) * ((S ∩ Icc 1 n).ncard : ℝ)

/-- Finite alteration by deleting a largest summand for each saturated sum. -/
def H2 : Prop :=
  ∀ k N : ℕ, 0 < k → ∀ S : Set ℕ, S ⊆ Iic N → (∀ m, sumRep S m ≤ k) →
    ∃ T : Set ℕ, T ⊆ S ∧ (∀ m, sumRep T m < k) ∧
      ∀ n : ℕ, (S ∩ Icc 1 n).ncard ≤ (T ∩ Icc 1 n).ncard +
        ({m : ℕ | m ≤ 2*n ∧ sumRep S m = k}).ncard

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1.H2 := by
  classical
  intro sample alter g hg A cap dense shifts
  obtain ⟨C, L, samples⟩ := sample g hg A cap dense shifts
  let decode (f : ℕ → Bool) := {i : ℕ | f i = true}
  let good (f : ℕ → Bool) (n : ℕ) : Prop :=
    (f n = true → n ∈ A) ∧ sumRep (decode f) n < 2*g ∧
    (L ≤ n → Real.sqrt (n : ℝ) ≤ (C : ℝ) * (((decode f ∩ Icc 1 n).ncard) : ℝ))
  have localGood (N : ℕ) : ∃ f : ℕ → Bool, ∀ n ≤ N, good f n := by
    obtain ⟨S, sub, budget⟩ := samples N
    have mono (m : ℕ) : sumRep S m ≤ 2*g := by
      apply le_trans _ (cap m)
      simp only [sumRep_def]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp, hx, hy⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp, (sub hx).1, (sub hy).1⟩
    obtain ⟨T, ts, small, loss⟩ := alter (2*g) N (by omega) S (fun _ h ↦ (sub h).2) mono
    let f : ℕ → Bool := fun i ↦ decide (i ∈ T)
    have eq : decode f = T := by ext i; exact decide_eq_true_iff
    refine ⟨f, fun n hn ↦ ?_⟩
    unfold good
    rw [eq]
    refine ⟨fun h ↦ (sub (ts (of_decide_eq_true h))).1, small n, fun hl ↦ ?_⟩
    have hloss : ((S ∩ Icc 1 n).ncard : ℝ) ≤ ((T ∩ Icc 1 n).ncard : ℝ) +
        (({m : ℕ | m ≤ 2*n ∧ sumRep S m = 2*g}).ncard : ℝ) := by
      exact_mod_cast loss n
    have h := (budget n hl hn).trans (mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg C))
    rw [mul_add] at h
    exact le_of_add_le_add_right h
  have globalGood : ∃ f : ℕ → Bool, ∀ n, good f n := by
    by_contra! bad
    let V (n : ℕ) := {f : ℕ → Bool | ¬ good f n}
    have op (n : ℕ) : IsOpen (V n) := by
      apply isOpen_prefix n
      intro f b h
      unfold good decode
      rw [h n le_rfl, sumRep_decode_congr h, count_decode_congr h]
    have cover : (univ : Set (ℕ → Bool)) ⊆ ⋃ n, V n := by
      intro f _
      exact mem_iUnion.mpr (bad f)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V op cover
    obtain ⟨f, hf⟩ := localGood (s.sup id)
    obtain ⟨n, hn, fail⟩ := mem_iUnion₂.mp (hs (mem_univ f))
    exact fail (hf n (Finset.le_sup (f := id) hn))
  obtain ⟨f, hf⟩ := globalGood
  refine ⟨decode f, fun n hn ↦ (hf n).1 hn, fun n ↦ ?_, ?_⟩
  · have := (hf n).2.1
    omega
  · apply Asymptotics.IsBigO.of_bound (C : ℝ)
    filter_upwards [eventually_ge_atTop L] with n hn
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_natCast] using
      (hf n).2.2 hn

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R2
