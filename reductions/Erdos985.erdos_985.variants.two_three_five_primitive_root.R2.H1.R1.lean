import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2

namespace OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2_H1_R1

open Filter Finset
open scoped Classical

/-- Switching estimate with no restriction on the balance of two factors.
Four factors above the roughness threshold would already exceed x. -/
def H1 : Prop := ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
  c * x / Real.log x ^ 2 + #(((((range (x + 1)).filter fun p => p.Prime ∧ p % 120 = 53 ∧
    (x : ℝ) ^ (1 / 4 + a) < ((p - 1) / 4).minFac)).filter fun p => ∃ i j k : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧
    (p - 1) / 4 = i * (j * k))) ≤ (#(((range (x + 1)).filter fun p => p.Prime ∧ p % 120 = 53 ∧
    (x : ℝ) ^ (1 / 4 + a) < ((p - 1) / 4).minFac)) : ℝ)

/-- Uniform upper bound sieve for the two linear forms r and 4qr+1. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ q : ℕ,
  q.Prime → q ^ 2 ≤ x →
  (#(((range (x + 1)).filter fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ p = 4 * (q * r) + 1)) : ℝ) ≤ (C * x / Real.log x ^ 2) * (q : ℝ)⁻¹

/-- Short reciprocal prime sum, obtainable by partial summation from Chebyshev. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℕ in atTop,
  ∑ q ∈ ((range (x + 1)).filter fun q => q.Prime ∧ q ^ 2 ≤ x ∧
    (x : ℝ) ^ (1 / 2 - d) ≤ q), (q : ℝ)⁻¹ ≤ ε

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2.H1 := by
  rintro ⟨a, c, ha, hc, hs⟩ ⟨C, hC, hu⟩ hm
  obtain ⟨d, hd, hb⟩ := hm (c / (2 * C)) (by positivity)
  refine ⟨min a d, lt_min ha hd, c / 2, by positivity, ?_⟩
  filter_upwards [hs, hu, hb, eventually_ge_atTop 1] with x hx hU hB hx1
  let rough (x : ℕ) (a : ℝ) : Finset ℕ :=
    (range (x + 1)).filter fun p => p.Prime ∧ p % 120 = 53 ∧
      (x : ℝ) ^ (1 / 4 + a) < ((p - 1) / 4).minFac
  let triples (x : ℕ) (a : ℝ) : Finset ℕ :=
    (rough x a).filter fun p => ∃ i j k : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧
      (p - 1) / 4 = i * (j * k)
  let band (x : ℕ) (d : ℝ) : Finset ℕ :=
    (range (x + 1)).filter fun q => q.Prime ∧ q ^ 2 ≤ x ∧
      (x : ℝ) ^ (1 / 2 - d) ≤ q
  let pairs (x q : ℕ) : Finset ℕ :=
    (range (x + 1)).filter fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ p = 4 * (q * r) + 1
  let bad := (band x d).biUnion (pairs x)
  have hbad : (#bad : ℝ) ≤ c / 2 * x / Real.log x ^ 2 := by
    calc
      _ ≤ ∑ q ∈ band x d, (#(pairs x q) : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := band x d) (t := pairs x))
      _ ≤ ∑ q ∈ band x d, C * x / Real.log x ^ 2 * (q : ℝ)⁻¹ := by
        apply sum_le_sum
        intro q hq
        obtain ⟨_, hp, hsq, _⟩ := mem_filter.mp hq
        exact hU q hp hsq
      _ ≤ C * x / Real.log x ^ 2 * (c / (2 * C)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by
        rw [div_mul_eq_mul_div, mul_right_comm C, ← mul_div_assoc]
        congr 1
        field_simp
  have hcount : c / 2 * x / Real.log x ^ 2 ≤
      (#((rough x a \ triples x a) \ bad) : ℝ) := by
    have h := card_le_card_sdiff_add_card (s := rough x a) (t := triples x a)
    have h' := card_le_card_sdiff_add_card (s := rough x a \ triples x a) (t := bad)
    have hh : (#(rough x a) : ℝ) ≤ #(rough x a \ triples x a) + (#(triples x a) : ℝ) := by exact_mod_cast h
    have hh' : (#(rough x a \ triples x a) : ℝ) ≤ #((rough x a \ triples x a) \ bad) + (#bad : ℝ) := by exact_mod_cast h'
    have he : c / 2 * x / Real.log x ^ 2 = (c * x / Real.log x ^ 2) / 2 := by ring
    linarith
  refine hcount.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨hp, nb⟩ := mem_sdiff.mp hp
  obtain ⟨hr, nt⟩ := mem_sdiff.mp hp
  obtain ⟨hpx, hprime, hmod, hrough⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨hpx, hprime, hmod, ?_⟩
  by_cases hn : ((p - 1) / 4).Prime
  · exact Or.inl hn
  let n := (p - 1) / 4
  let q := n.minFac
  let r := n / q
  have hn2 : 2 ≤ n := by unfold n; omega
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have he : n = q * r := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  have hr2 : 2 ≤ r := hq.two_le.trans (Nat.minFac_le_div (by omega) hn)
  have hpr : r.Prime := by
    by_contra h
    apply nt
    refine mem_filter.mpr ⟨hr, q, r.minFac, r / r.minFac, hq.two_le, ?_, ?_, ?_⟩
    · exact (Nat.minFac_prime (by omega)).two_le
    · exact (Nat.minFac_prime (by omega)).two_le.trans (Nat.minFac_le_div (by omega) h)
    · rw [Nat.mul_div_cancel' (Nat.minFac_dvd r)]
      exact he
  have hreal : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  refine Or.inr ⟨q, r, hq, hpr, he, lt_of_le_of_lt
    (Real.rpow_le_rpow_of_exponent_le hreal (add_le_add_right (min_le_left a d) _)) hrough, ?_⟩
  by_contra! h
  apply nb
  have hpx' := mem_range.mp hpx
  have hnle : n ≤ x := by unfold n; omega
  have hsq : q ^ 2 ≤ x := (Nat.minFac_sq_le_self (by omega) hn).trans hnle
  have hqe : q ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)
  refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hsq,
    le_trans (Real.rpow_le_rpow_of_exponent_le hreal
      (sub_le_sub_left (min_le_right a d) _)) h⟩, ?_⟩
  refine mem_filter.mpr ⟨hpx, hprime, r, hpr, ?_⟩
  rw [← he]
  unfold n
  omega

end OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2_H1_R1
