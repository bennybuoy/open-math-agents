import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1

/-! A single prime-gap table suffices for both primes. Above six million
even an absolute bound of one thousand on the gaps suffices. -/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R2

open Finset

/-- Small primes admit a successor within a square-root bound. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 6997 ≤ r → r < 6000000 →
    ∃ s : ℕ, s.Prime ∧ r < s ∧ 6 * (s - r)^2 ≤ r

/-- A uniform upper bound for the remaining prime gaps. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 6000000 ≤ r → r ≤ 4440000000000 →
    ∃ s : ℕ, s.Prime ∧ r < s ∧ s ≤ r + 1000

theorem below (small : H1) (large : H2) (x : ℕ)
    (lo : 7001 ≤ x) (hi : x ≤ 4440000000000) :
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 6 * (x - r)^2 ≤ x := by
  let S := (range (x + 1)).filter Nat.Prime
  have hS : S.Nonempty := ⟨6997, mem_filter.mpr
    ⟨mem_range.mpr (by omega), by norm_num⟩⟩
  let r := S.max' hS
  obtain ⟨hr, prime⟩ := mem_filter.mp (show r ∈ S from max'_mem S hS)
  have rx : r ≤ x := Nat.le_of_lt_succ (mem_range.mp hr)
  have low : 6997 ≤ r := le_max' S 6997 (mem_filter.mpr
    ⟨mem_range.mpr (by omega), by norm_num⟩)
  have next : ∃ s : ℕ, s.Prime ∧ r < s ∧ 6 * (s - r)^2 ≤ r := by
    by_cases h : r < 6000000
    · exact small r prime low h
    obtain ⟨s, hs, rs, ub⟩ := large r prime (by omega) (by omega)
    refine ⟨s, hs, rs, ?_⟩
    have b := Nat.pow_le_pow_left (show s - r ≤ 1000 by omega) 2
    omega
  obtain ⟨s, hs, rs, gap⟩ := next
  have xs : x < s := by
    by_contra! h
    have sr : s ≤ r := le_max' S s (mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩)
    omega
  exact ⟨r, prime, rx, (Nat.mul_le_mul_left 6
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right xs.le r) 2)).trans (gap.trans rx)⟩

/-- Weighted Cauchy inequality with weights chosen near the ratio √2. -/
theorem combine (N a b : ℕ) (lo : 7001 ≤ N)
    (ha : 6 * a^2 ≤ N) (hb : 6 * b^2 ≤ 2 * N) :
    (a + b)^2 + (a + b) < N := by
  have bound : 35 * (a + b)^2 ≤ 34 * N := by
    nlinarith [sq_nonneg (7 * (a : ℤ) - 5 * (b : ℤ))]
  have linear : 35 * (a + b) < N := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith
  omega

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1.H1 := by
  intro small large N lo hi comp
  obtain ⟨q, hq, qN, a⟩ := below small large N lo (by omega)
  have qlt : q < N := lt_of_le_of_ne qN (by rintro rfl; contradiction)
  obtain ⟨p, hp, px, b⟩ := below small large (N + q) (by omega) (by omega)
  have eq : N - q + (N + q - p) = 2 * N - p := by omega
  have gap := combine N (N - q) (N + q - p) lo a (by omega)
  rw [eq] at gap
  have lin : 2 * N - p ≤ (2 * N - p)^2 := Nat.le_self_pow (by decide) _
  exact ⟨p, q, hp, hq, by omega, by omega, by omega, by omega,
    mem_Icc.mpr ⟨by omega, qN⟩, by omega⟩

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R2
