import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R1

/-!
Split the backward prime sum at a variable length m. Brun–Titchmarsh
and Chebyshev give the comparison H1, and H2 is an upper Mertens bound.
The open input H3 asks for density Oδ(1/log n) only beyond a cutoff
whose double logarithm is at most δ log log n. This allows cutoffs
much larger than any fixed power of log n. Abel comparison is used twice.
-/

open Filter Finset OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1
open scoped Nat.Prime

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1_H1_R1

def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x k : ℕ, 1 ≤ k → k ≤ x →
    (π x : ℝ) - π (x - k) ≤ C * (1 + π k)

def H2 : Prop := ∃ B : ℝ, ∀ m : ℕ, 2 ≤ m →
    (∑ p ∈ (range (m + 1)).filter Nat.Prime, (1 : ℝ) / p) ≤ B + Real.log (Real.log m)

def H3 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, 2 ≤ m ∧ m < n ∧ Real.log (Real.log m) ≤ δ * Real.log (Real.log n) ∧
      ∀ k : ℕ, m < k → k < n →
        (π (n-1) : ℝ) - π (n-1-k) ≤ k * (K / Real.log n)


lemma compare_sum (N : ℕ) (hn : 1 ≤ N) (a b : ℕ → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ N → (∑ j ∈ Icc 1 k, a j) ≤ ∑ j ∈ Icc 1 k, b j) :
    (∑ j ∈ Icc 1 N, a j / j) ≤ ∑ j ∈ Icc 1 N, b j / j := by
  have hd : ∀ k : ℕ, 1 ≤ k → k ≤ N → 0 ≤ ∑ j ∈ Icc 1 k, (b j - a j) := by
    intro k hk hkn
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (h k hk hkn)
  have ht := (div_nonneg (hd N hn le_rfl) (Nat.cast_nonneg N)).trans
    (abel (fun j ↦ b j - a j) N hn hd)
  simp only [sub_div, sum_sub_distrib, sub_nonneg] at ht
  exact ht

theorem main : H1 → H2 → H3 → OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1.H1 := by
  rintro ⟨C,hC,hc⟩ ⟨B,hb⟩ h
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  obtain ⟨K,hK,hw⟩ := h (ε / 2 / C) (by positivity)
  have hl : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hw, hg.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop ((C*(1+B)+2*K)/(ε/2)))] with n hn hg' hl'
  obtain ⟨m,hm,hmn,hm',hk⟩ := hn
  cases n with
  | zero => omega
  | succ x =>
    simp only [Nat.succ_sub_one] at hk
    have hx : m ≤ x := by omega
    let w (x j : ℕ) : ℝ := if (x + 1 - j).Prime then 1 else 0
    have hs := compare_sum m (by omega) (w x)
      (fun j ↦ C * ((if j = 1 then 1 else 0) + (if j.Prime then 1 else 0))) (by
        intro k hk1 hkm
        unfold w
        rw [sum_window x k (hkm.trans hx), ← mul_sum, sum_add_distrib, sum_prime_ind]
        simpa [hk1] using hc x k hk1 (hkm.trans hx))
    simp only [mul_div_assoc, ← mul_sum, add_div, sum_add_distrib, sum_inv_primes] at hs
    have hi : (∑ j ∈ Icc 1 m, (if j = 1 then (1:ℝ) else 0) / j) = 1 := by
      simp [ite_div, show 1 ≤ m by omega]
    rw [hi] at hs
    let D := K / Real.log (↑(x+1 : ℕ))
    have hp : 0 < Real.log (↑(x+1 : ℕ)) := by linarith
    have hd : 0 ≤ D := div_nonneg hK.le hp.le
    have ht := compare_sum x (by omega) (w x)
      (fun j ↦ (if j ≤ m then w x j else 0) + D) (by
        intro k hk1 hkx
        rw [sum_add_distrib, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
          nsmul_eq_mul]
        by_cases hkm : k ≤ m
        · rw [sum_congr (s₁ := Icc 1 k) (f := fun j ↦ if j ≤ m then w x j else 0)
            (g := w x) rfl (fun j hj ↦ if_pos ((mem_Icc.mp hj).2.trans hkm))]
          exact le_add_of_nonneg_right (by positivity)
        · apply le_add_of_nonneg_of_le
          · unfold w
            exact sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
          · unfold w
            rw [sum_window x k hkx]
            exact hk k (by omega) (by omega))
    have hf : (Icc 1 x).filter (fun j ↦ j ≤ m) = Icc 1 m := by
      ext j
      simp only [mem_filter, mem_Icc]
      omega
    simp only [add_div, sum_add_distrib, ite_div, zero_div, ← sum_filter, hf] at ht
    have hh : (∑ j ∈ Icc 1 x, D / j) ≤ 2*K := by
      simp_rw [div_eq_mul_inv, ← mul_sum]
      have hh' := harmonic_le_one_add_log x
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh'
      simp only [Rat.cast_inv, Rat.cast_natCast] at hh'
      have hlog := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
        (show (x:ℝ) ≤ ↑(x+1 : ℕ) by push_cast; linarith)
      apply (mul_le_mul_of_nonneg_left (hh'.trans
        (show 1 + Real.log x ≤ 2 * Real.log (↑(x+1 : ℕ)) by linarith)) hd).trans
      unfold D
      exact le_of_eq (by field_simp)
    rw [f_succ, Real.norm_of_nonneg (sum_nonneg (fun j _ ↦ div_nonneg
      (by split_ifs <;> norm_num) (Nat.cast_nonneg j)))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.le_norm_self _) he.le)
    have hu := (div_le_iff₀ (half_pos he)).mp hl'
    have hv := mul_le_mul_of_nonneg_left hm' hC.le
    rw [← mul_assoc, mul_div_cancel₀ _ hC.ne'] at hv
    change (∑ j ∈ Icc 1 x, w x j / j) ≤ _
    linarith [mul_le_mul_of_nonneg_left (hb m hm) hC.le]
end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1_H1_R1
