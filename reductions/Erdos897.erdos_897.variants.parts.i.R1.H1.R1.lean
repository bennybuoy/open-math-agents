import OMAReductions.R_Erdos897_erdos_897_variants_parts_i_R1

namespace OMA.R_Erdos897_erdos_897_variants_parts_i_R1_H1_R1

/-- Local oscillation on one dyadic block, with no slope to choose. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b) →
    ∀ (N : ℕ) (D : ℝ), 1 ≤ N →
    (∀ n : ℕ, 1 ≤ n → n ≤ N ^ k → |f (n + 1) - f n| ≤ D) →
    ∀ i n : ℕ, 2 ^ i ≤ n → n < 2 ^ (i + 1) → n ≤ N →
      |f n - f (2 ^ i)| ≤ k * D

/-- Finite stability of the additive equation. Subtract the line through the
endpoint and maximize the absolute residual. Doubling an index below the
midpoint costs one error, and above it use m + (2i-m) = i+i at cost two.
The version here only needs sums up to m, so in the latter case split i
as (m-i) + (2i-m) and also use i + (m-i) = m. -/
def H2 : Prop :=
  ∀ (g : ℕ → ℝ) (m : ℕ) (E : ℝ), 0 ≤ E → g 0 = 0 →
    (∀ i j : ℕ, i + j ≤ m → |g (i + j) - (g i + g j)| ≤ E) →
    ∃ a : ℝ, ∀ i : ℕ, i ≤ m → |g i - i * a| ≤ 2 * E

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_i_R1.H1 := by
  rintro ⟨k, hk⟩ hs
  refine ⟨5*k + 6, ?_⟩
  intro f hf N D hN hd ε he
  have d := hd 1 le_rfl (Nat.one_le_pow _ _ hN)
  have hD := (abs_nonneg _).trans d
  have one : f 1 = 0 := by
    have h := hf 1 1 (by decide) (by decide) (by decide)
    rw [one_mul] at h
    linarith
  rw [one, sub_zero] at d
  by_cases small : N = 1
  · refine ⟨0, ?_⟩
    intro n hn hn'
    have : n = 1 := by omega
    rw [this, one, zero_mul, sub_zero, abs_zero]
    positivity
  have N2 : 2 ≤ N := by omega
  let m := Nat.log 2 N
  have hm : 1 ≤ m := Nat.log_pos (by decide) N2
  have mp : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have block := hk f hf (N^2) D (Nat.one_le_pow _ _ hN) (fun n hn hu =>
    hd n hn (hu.trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hN (by omega))))
  have nn : N ≤ N^2 := by nlinarith
  let g : ℕ → ℝ := fun i => f (2^i)
  have gz : g 0 = 0 := by simp [g, one]
  have kd : 0 ≤ (k : ℝ) * D := by positivity
  have approx : ∀ i j : ℕ, i+j ≤ m →
      |g (i+j) - (g i + g j)| ≤ (k : ℝ)*D + D := by
    intro i j hij
    by_cases z : j = 0
    · simp only [z, add_zero, gz, sub_self, abs_zero]
      positivity
    have jp : 1 < 2^j := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) z
    have p : 2^(i+j) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hij).trans mp
    have q : 2^j ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j ≤ i+j by omega)).trans p
    have cp : Nat.Coprime (2^i) (2^j+1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      exact Even.add_one (Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) z)
    have lo : 2^(i+j) ≤ 2^i*(2^j+1) := by rw [pow_add]; gcongr; omega
    have hi : 2^i*(2^j+1) < 2^(i+j+1) := by
      rw [pow_succ, pow_add, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have b := block (i+j) _ lo hi (by rw [pow_succ] at hi; nlinarith)
    rw [hf _ _ (by positivity) (by positivity) cp] at b
    have t := hd (2^j) jp.le (q.trans (Nat.le_self_pow (by omega) _))
    unfold g
    rw [abs_le] at b t ⊢
    constructor <;> linarith
  obtain ⟨a, ha⟩ := hs g m _ (by positivity) gz approx
  have a1 := ha 1 hm
  simp only [g, pow_one, Nat.cast_one, one_mul] at a1
  have ab : |a| ≤ 2*((k : ℝ)*D+D)+D := by
    rw [abs_le] at d a1 ⊢
    constructor <;> linarith
  refine ⟨a / Real.log 2, ?_⟩
  intro n hn hu
  let i := Nat.log 2 n
  have il : i ≤ m := Nat.log_mono_right hu
  have lo : 2^i ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hi : n < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) n
  have b := block i n lo hi (hu.trans nn)
  have t := ha i il
  change |f (2^i) - i*a| ≤ _ at t
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l := Real.log_le_log (by positivity : (0:ℝ) < 2^i)
    (show (2:ℝ)^i ≤ n by exact_mod_cast lo)
  have u := Real.log_le_log (by positivity : (0:ℝ) < n)
    (show (n:ℝ) ≤ 2^(i+1) by exact_mod_cast hi.le)
  rw [Real.log_pow] at l u
  push_cast at u
  have r : |(i:ℝ) - Real.log n / Real.log 2| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h := (div_le_iff₀ lp).mpr (show Real.log n ≤ (i+1:ℝ)*Real.log 2 from u)
      linarith
    · have h := (le_div_iff₀ lp).mpr l
      linarith
  have e : |i*a - a / Real.log 2 * Real.log n| ≤ 2*((k : ℝ)*D+D)+D := by
    rw [show (i:ℝ)*a - a / Real.log 2 * Real.log n =
      ((i:ℝ) - Real.log n / Real.log 2)*a by ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) r).trans ab
  rw [abs_le] at b t e ⊢
  push_cast
  constructor <;> linarith

end OMA.R_Erdos897_erdos_897_variants_parts_i_R1_H1_R1
