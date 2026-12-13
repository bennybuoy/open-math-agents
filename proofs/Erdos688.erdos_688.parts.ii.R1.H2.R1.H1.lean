import OMAReductions.R_Erdos688_erdos_688_parts_ii_R1_H2_R1

/-! A periodic factorial weight for the dyadic prime interval. -/

open Finset Real Filter
open ArithmeticFunction hiding log

namespace Dyadic688

noncomputable def F (n : ℕ) := ∑ i ∈ range (n+1), log (i : ℝ)

lemma expandF (n d : ℕ) (_hd : 0 < d) :
    F (n / d) = ∑ p ∈ range (n+1), (↑(n / p / d) : ℝ) * Λ p := by
  have h : n / d ≤ n := Nat.div_le_self _ _
  unfold F
  calc
    _ = ∑ i ∈ range (n/d+1), ∑ p ∈ range (n+1),
        if i ≠ 0 ∧ p ∣ i then Λ p else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← vonMangoldt_sum, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [Nat.mem_divisors, mem_filter, mem_range]
      have hi' := mem_range.mp hi
      exact ⟨fun ⟨a,b⟩ => ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero b) a; omega,b,a⟩,
        fun ⟨_,b,a⟩ => ⟨a,b⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul,
        Nat.div_div_eq_div_mul, mul_comm d p, ← Nat.div_div_eq_div_mul]

lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (log a - log b) ≤ a - b := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  exact (le_div_iff₀' hb).mp (by rw [sub_div, div_self hb.ne']; exact h)

lemma approxF (k : ℕ) (hk : 1 ≤ k) :
    k * log (k : ℝ) - k + 1 ≤ F k ∧ F k ≤ (k+1 : ℝ) * log k - k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [F, sum_range_succ]
  | succ k hk ih =>
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    have he : F (k+1) = F k + log (↑k + 1) := by
      simp only [F, sum_range_succ _ (k+1), Nat.cast_add, Nat.cast_one]
    rw [he]
    push_cast
    constructor
    · linarith [ih.1, tangent (a := k+1) (by positivity) hp]
    · linarith [ih.2, tangent hp (b := k+1) (by positivity)]

lemma bounds (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    let y := (n : ℝ) / d * (log n - log d - 1)
    y - log n ≤ F (n/d) ∧ F (n/d) ≤ y + log n + 1 := by
  let k := n/d
  let x := (n : ℝ) / d
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have np : (0 : ℝ) < n := by exact_mod_cast (hd.trans_le hn)
  have h₁ : (k : ℝ) ≤ x := (le_div_iff₀ dp).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have h₂ : x < (k : ℝ) + 1 := (div_lt_iff₀ dp).mpr (by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k))
  have hx := hp.trans_le h₁
  have hl := log_le_log hp h₁
  have hu := log_le_log hx (show x ≤ (n : ℝ) from div_le_self np.le (by exact_mod_cast hd))
  dsimp only
  rw [← log_div np.ne' dp.ne']
  change x * (log x - 1) - log n ≤ F k ∧ F k ≤ x * (log x - 1) + log n + 1
  obtain ⟨a,b⟩ := approxF k hk
  constructor
  · nlinarith [tangent hx hp, mul_nonneg (sub_nonneg.mpr h₂.le)
      ((log_natCast_nonneg k).trans hl)]
  · nlinarith [tangent hp hx, mul_nonneg (sub_nonneg.mpr h₁) (log_natCast_nonneg k)]

noncomputable def W (q : ℕ) : ℝ :=
  q - 2 * (↑(q/2) : ℝ) - ↑(q/3) + ↑(q/4) + ↑(q/6) - ↑(q/12)

lemma weight (q : ℕ) : 0 ≤ W q := by
  have h : 2 * (q/2) + q/3 + q/12 ≤ q + q/4 + q/6 := by
    have ht : ∀ r : ℕ, r < 12 → 2 * (r/2) + r/3 + r/12 ≤ r + r/4 + r/6 := by
      intro r hr
      interval_cases r <;> decide
    have := ht (q%12) (Nat.mod_lt _ (by decide))
    omega
  unfold W
  have hh : 2 * (↑(q/2) : ℝ) + ↑(q/3) + ↑(q/12) ≤ (q : ℝ) + ↑(q/4) + ↑(q/6) := by
    exact_mod_cast h
  linarith

noncomputable def S (n : ℕ) := ∑ p ∈ range (n+1), W (n/p) * Λ p

lemma upper (n : ℕ) (hn : 12 ≤ n) :
    S n ≤ 0.63 * n + 7 * log n + 3 := by
  have he : S n = F n - 2 * F (n/2) - F (n/3) + F (n/4) + F (n/6) - F (n/12) := by
    have h := expandF n 1 (by decide)
    simp only [Nat.div_one] at h
    rw [h, expandF n 2 (by decide), expandF n 3 (by decide), expandF n 4 (by decide),
      expandF n 6 (by decide), expandF n 12 (by decide)]
    simp only [S, W, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [he]
  have a := (bounds n 1 (by decide) (by omega)).2
  have b := (bounds n 2 (by decide) (by omega)).1
  have c := (bounds n 3 (by decide) (by omega)).1
  have d := (bounds n 4 (by decide) (by omega)).2
  have e := (bounds n 6 (by decide) (by omega)).2
  have f := (bounds n 12 (by decide) hn).1
  have l4 : log 4 = log 2 + log 2 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l6 : log 6 = log 2 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l12 : log 12 = log 4 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num [l12,l6,l4] at a b c d e f
  have h : log 2 / 2 + log 3 / 4 ≤ 0.63 := by linarith [log_two_lt_d9, log_three_lt_d9]
  linarith only [a,b,c,d,e,f,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

lemma lower (n : ℕ) (hl : 100 ≤ log n) (hn : 12 ≤ n) :
    (((Ioc (n/2) n).filter Nat.Prime).card : ℝ) * (0.68 * Nat.log 2 n) ≤ S n := by
  have np : 0 < n := by omega
  have hlog : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 np.ne'
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (s := (Ioc (n/2) n).filter Nat.Prime) (t := range (n+1))
    (f := fun p => W (n/p) * Λ p) ?_ ?_)
  · intro p hp
    obtain ⟨hi, prime⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    have hq : n/p = 1 := by
      have := (Nat.div_lt_iff_lt_mul prime.pos).mpr (show n < 2*p by omega)
      have := (Nat.le_div_iff_mul_le prime.pos).mpr (show 1*p ≤ n by omega)
      omega
    rw [hq, show W 1 = 1 by norm_num [W], one_mul, vonMangoldt_apply_prime prime]
    have hp' : (0 : ℝ) < p := by exact_mod_cast prime.pos
    have ht := log_le_log (show (0 : ℝ) < n by positivity)
      (show (n : ℝ) ≤ 2*p by exact_mod_cast (show n ≤ 2*p by omega))
    rw [log_mul (by norm_num) hp'.ne'] at ht
    linarith [log_two_lt_d9, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  · intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hp).1).2)
  · exact fun _ _ _ => mul_nonneg (weight _) vonMangoldt_nonneg

end Dyadic688

open Dyadic688

theorem OMA.solution : OMA.R_Erdos688_erdos_688_parts_ii_R1_H2_R1.H1 := by
  have h : ∀ᶠ n : ℕ in atTop, 12 ≤ n ∧ 100 ≤ log n ∧ log n ≤ 0.001 * n := by
    filter_upwards [eventually_ge_atTop 12,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 100),
      tendsto_natCast_atTop_atTop.eventually
        (isLittleO_log_id_atTop.bound (show (0 : ℝ) < 0.001 by norm_num))]
      with n hn hl hb
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hb
    exact ⟨hn,hl,hb⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hN n hn
  apply (Nat.le_div_iff_mul_le (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n))).2
  suffices (((Ioc (n/2) n).filter Nat.Prime).card : ℝ) * Nat.log 2 n ≤ n by
    exact_mod_cast this
  linarith [lower n hb ha, upper n ha]
