import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1

/-- Exact packing by disjoint sets of positive multiples. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A →
    (∑ a ∈ A, n / a) + (Erdos542.uncovered n A).card = n

/-- Count only large generators. Each contributes a score in 0,...,L-1,
measuring the unused fraction of its last spacing in units of 1/L.
The uncovered integers have capacity L each, with n extra units allowed. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ,
    Erdos542.IsLcmFree n A →
    (∑ a ∈ A, if n / a < L then L * (n % a) / a else 0) ≤
      L * (Erdos542.uncovered n A).card + n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H2 := by
  intro pack score k
  let L := 3 * (k + 1)
  have hL : 0 < L := by unfold L; omega
  obtain ⟨N, hN⟩ := score L hL
  refine ⟨N + 1, ?_⟩
  intro n hn A hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  let s := fun a : ℕ => if n / a < L then L * (n % a) / a else 0
  have hs : (∑ a ∈ A, s a) ≤ L * (Erdos542.uncovered n A).card + n :=
    hN n (by omega) A hA
  have hp := pack n A hA
  have hc : A.card ≤ n := by
    simpa using Finset.card_le_card hA.1
  have total : (∑ a ∈ A, ((L + 1) * (n / a) + s a + 1)) ≤ L * n + 3 * n := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, mul_one]
    have he := congrArg (fun x : ℕ => L * x) hp
    rw [Nat.mul_add] at he
    rw [Nat.add_mul, one_mul]
    omega
  have bound : (L : ℝ) * n * (∑ a ∈ A, (1 : ℝ) / a) ≤
      (L : ℝ) * n + 3 * n := by
    rw [Finset.mul_sum]
    refine le_trans (b := ((∑ a ∈ A, ((L + 1) * (n / a) + s a + 1) : ℕ) : ℝ)) ?_
      (by exact_mod_cast total)
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro a ha
    have ha' : 0 < a := (Finset.mem_Icc.mp (hA.1 ha)).1
    have rem : L * (n % a) ≤ (n / a + s a + 1) * a := by
      unfold s
      split
      · have h := Nat.mod_add_div (L * (n % a)) a
        have hm := Nat.mod_lt (L * (n % a)) ha'
        rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_comm (L * (n % a) / a) a]
        omega
      · rename_i h
        have := Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.mod_lt n ha').le
        simp only [add_zero, Nat.add_mul, one_mul]
        omega
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast ha' : (0 : ℝ) < a)]
    have key : L * n ≤ ((L + 1) * (n / a) + s a + 1) * a := by
      calc
        L * n = L * (n % a) + L * (a * (n / a)) := by
          rw [← Nat.mul_add, Nat.mod_add_div]
        _ ≤ (n / a + s a + 1) * a + L * (a * (n / a)) := Nat.add_le_add_right rem _
        _ = _ := by ring
    exact_mod_cast key
  apply le_of_mul_le_mul_left _ (mul_pos hl hn')
  refine bound.trans (le_of_eq ?_)
  unfold L
  push_cast
  field_simp
  <;> ring

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1
