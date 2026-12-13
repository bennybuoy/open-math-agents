import OMAReductions.R_Erdos408_erdos_408_parts_ii_R2

namespace OMA.R_Erdos408_erdos_408_parts_ii_R2_H2_R1

/-- Construct the completely additive weight by descending prime recursion.
A clock within one unit of it drops exactly once at each nonterminal step.
The intended correction adds one on odd integers greater than one. -/
def H1 : Prop :=
  ∃ A B : ℕ → ℕ, A 2 = 1 ∧
    (∀ a b : ℕ, 0 < a → 0 < b → A (a * b) = A a + A b) ∧
    (∀ p : ℕ, Nat.Prime p → 2 < p → A p = A (p - 1)) ∧
    B 1 = 0 ∧ (∀ n : ℕ, 2 ≤ n → B n = B (Nat.totient n) + 1) ∧
    ∀ n : ℕ, 2 ≤ n → A n ≤ B n ∧ B n ≤ A n + 1

/-- Mean absolute error estimate for the additive weight specified solely
by its prime recursion. The unit allowance absorbs the parity correction. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, A 2 = 1 →
    (∀ a b : ℕ, 0 < a → 0 < b → A (a * b) = A a + A b) →
    (∀ p : ℕ, Nat.Prime p → 2 < p → A p = A (p - 1)) →
    ∃ β : ℝ, 0 ≤ β ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.range N, if 2 ≤ n then
        (|(A n : ℝ) - β * Nat.log 2 n| + 1) / Nat.log 2 n else (1 : ℝ)) ≤ ε * N

lemma clock (B : ℕ → ℕ) (h1 : B 1 = 0)
    (step : ∀ n : ℕ, 2 ≤ n → B n = B (Nat.totient n) + 1)
    (k n : ℕ) (hn : 0 < n) :
    (B n ≤ k → Nat.totient^[k] n = 1) ∧ (k < B n → 2 ≤ Nat.totient^[k] n) := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 1
    · simp [h, h1]
    · have := step n (by omega)
      simp only [Function.iterate_zero_apply]
      omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : n = 1
    · simp [h, h1, Function.iterate_fixed Nat.totient_one]
    rw [step n (by omega)]
    simpa using ih (Nat.totient n) (Nat.totient_pos.mpr hn)

theorem main : H1 → H2 → OMA.R_Erdos408_erdos_408_parts_ii_R2.H2 := by
  rintro ⟨A, B, ha, hadd, hp, hb, hs, hab⟩ h
  obtain ⟨β, hβ, mean⟩ := h A ha hadd hp
  refine ⟨β, hβ, ?_⟩
  intro a b q hq hl hu m hm
  let d : ℝ := min 1 (min (β * q - a) (b - β * q))
  have hd : 0 < d := lt_min zero_lt_one (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨N₀, bound⟩ := mean (d / (q * (m : ℝ))) (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hN
  let E (n : ℕ) : ℝ := if 2 ≤ n then
    (|(A n : ℝ) - β * Nat.log 2 n| + 1) / Nat.log 2 n else 1
  let P (n : ℕ) := Nat.totient^[b * Nat.log 2 n / q] n = 1 ∧
    (0 < a → 2 ≤ Nat.totient^[a.toNat * Nat.log 2 n / q] n)
  have good (n : ℕ) (he : E n * q < d) : P n := by
    unfold E at he
    split at he
    case isFalse =>
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith [show d ≤ 1 from min_le_left _ _]
    case isTrue hn =>
      have hL : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast Nat.log_pos (by decide) hn
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL] at he
      obtain ⟨hlo, hhi⟩ := hab n hn
      have lo : (A n : ℝ) ≤ B n := by exact_mod_cast hlo
      have hi : (B n : ℝ) ≤ A n + (1 : ℝ) := by exact_mod_cast hhi
      have dl : d ≤ β * q - a := le_trans (min_le_right _ _) (min_le_left _ _)
      have du : d ≤ b - β * q := le_trans (min_le_right _ _) (min_le_right _ _)
      have abs1 := le_abs_self ((A n : ℝ) - β * Nat.log 2 n)
      have abs2 := neg_le_abs ((A n : ℝ) - β * Nat.log 2 n)
      constructor
      · apply (clock B hb hs _ n (by omega)).1
        apply (Nat.le_div_iff_mul_le hq).2
        have hr : (B n : ℝ) * q ≤ b * (Nat.log 2 n : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right du hL.le,
            mul_le_mul_of_nonneg_right hi hqr.le, mul_le_mul_of_nonneg_right abs1 hqr.le]
        exact_mod_cast hr
      · intro ha'
        apply (clock B hb hs _ n (by omega)).2
        apply (Nat.div_lt_iff_lt_mul hq).2
        have hr : (a : ℝ) * Nat.log 2 n < B n * (q : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right dl hL.le,
            mul_le_mul_of_nonneg_right lo hqr.le, mul_le_mul_of_nonneg_right abs2 hqr.le]
        rw [← Int.toNat_of_nonneg ha'.le] at hr
        exact_mod_cast hr
  letI : DecidablePred P := fun n => by unfold P; infer_instance
  have est : (N : ℝ) * d ≤
      ((Finset.range N).filter P).card * d + (∑ n ∈ Finset.range N, E n) * q := by
    rw [Finset.sum_mul]
    have aux := Finset.sum_le_sum (s := Finset.range N)
      (f := fun _ => d) (g := fun n => (if P n then d else 0) + E n * q) (by
        intro n _
        by_cases hn : P n
        · simp only [if_pos hn, le_add_iff_nonneg_right]
          unfold E
          split <;> positivity
        · simp only [if_neg hn, zero_add]
          exact le_of_not_gt (fun ht => hn (good n ht)))
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter] using aux
  have em : (∑ n ∈ Finset.range N, E n) * (q * (m : ℝ)) ≤ d * N := by
    rw [← le_div_iff₀ (by positivity : (0 : ℝ) < q * m), mul_div_right_comm]
    exact bound N hN
  have res : ((m : ℝ) - 1) * N ≤ m * (((Finset.range N).filter P).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hd
    linarith [mul_le_mul_of_nonneg_right est hmr.le]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm] at res
  exact_mod_cast res

end OMA.R_Erdos408_erdos_408_parts_ii_R2_H2_R1
