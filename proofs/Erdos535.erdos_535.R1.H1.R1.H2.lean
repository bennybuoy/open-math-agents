import OMAReductions.R_Erdos535_erdos_535_R1_H1_R1

open Finset

private lemma mass (n : ℕ) :
    (∑ j ∈ range n, (2 : ℝ)⁻¹ ^ (j+1)) + (2 : ℝ)⁻¹ ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith

private lemma thin (P A : Finset ℕ) :
    ∃ (B : Finset ℕ) (e : ℕ → ℕ), B ⊆ A ∧
      (∑ a ∈ A, (2 : ℝ)⁻¹ ^ (∑ p ∈ P, a.factorization p)) ≤ (B.card : ℝ) ∧
      ∀ a ∈ B, ∀ p ∈ P, p ∈ a.primeFactors → a.factorization p = e p := by
  induction P using Finset.induction_on generalizing A with
  | empty => exact ⟨A, fun _ => 0, by simp⟩
  | @insert p P hp ih =>
    let n := A.sup (fun a => a.factorization p) + 1
    let w := fun a : ℕ => (2 : ℝ)⁻¹ ^ (∑ q ∈ P, a.factorization q)
    let T := fun j : ℕ => A.filter fun a => p ∉ a.primeFactors ∨ a.factorization p = j+1
    let f := fun j => ∑ a ∈ T j, w a
    obtain ⟨i, _, hi⟩ := exists_max_image (range (n+1)) f ⟨0, by simp⟩
    obtain ⟨B, e, sub, size, good⟩ := ih (T i)
    refine ⟨B, Function.update e p (i+1), sub.trans (filter_subset _ _), ?_, ?_⟩
    · apply le_trans _ size
      change _ ≤ f i
      calc
        _ ≤ (∑ j ∈ range n, (2 : ℝ)⁻¹ ^ (j+1) * f j) + (2 : ℝ)⁻¹ ^ n * f n := by
          simp only [f, T, sum_filter, mul_sum]
          rw [sum_comm, ← sum_add_distrib]
          apply sum_le_sum
          intro a ha
          rw [sum_insert hp, pow_add]
          by_cases h : p ∈ a.primeFactors
          · have hn : a.factorization p < n :=
              Nat.lt_succ_of_le (le_sup (f := fun b : ℕ => b.factorization p) ha)
            have hz : a.factorization p ≠ 0 := by
              rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
            have hjn : j ∈ range n := mem_range.mpr (by omega)
            have hne : j ≠ n := by omega
            simp [h, hj, hne, mul_ite, hjn, w]
          · have hz : a.factorization p = 0 := by
              rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
            simp only [h, not_false_eq_true, true_or, if_true, hz, pow_zero, one_mul]
            rw [← sum_mul, ← add_mul, mass, one_mul]
        _ ≤ (∑ j ∈ range n, (2 : ℝ)⁻¹ ^ (j+1) * f i) + (2 : ℝ)⁻¹ ^ n * f i := by
          apply add_le_add
          · apply sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (hi j (mem_range.mpr
              (Nat.lt_succ_of_lt (mem_range.mp hj)))) (by positivity)
          · exact mul_le_mul_of_nonneg_left (hi n (by simp)) (by positivity)
        _ = f i := by rw [← sum_mul, ← add_mul, mass, one_mul]
    · intro a ha q hq hqa
      rcases mem_insert.mp hq with rfl | hq
      · rw [Function.update_self]
        exact (mem_filter.mp (sub ha)).2.resolve_left (not_not.mpr hqa)
      · rw [Function.update_of_ne (show q ≠ p from fun he => hp (he ▸ hq))]
        exact good a ha q hq hqa

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R1_H1_R1.H2 := by
  intro k A hA
  let P := A.biUnion Nat.primeFactors
  obtain ⟨B, e, sub, size, good⟩ := thin P A
  have inc (a : ℕ) (ha : a ∈ A) : a.primeFactors ⊆ P :=
    fun _ hp => mem_biUnion.mpr ⟨a, ha, hp⟩
  refine ⟨B, e, sub, ?_, fun a ha p hp => good a ha p (inc a (sub ha) hp) hp⟩
  have eq (a : ℕ) (ha : a ∈ A) : (∑ p ∈ P, a.factorization p) = k := by
    rw [← (hA a ha).2, ArithmeticFunction.cardFactors_eq_sum_factorization,
      Finsupp.sum, Nat.support_factorization]
    exact (sum_subset (inc a ha) (fun p _ hp => by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization])).symm
  rw [sum_congr rfl (fun a ha => congrArg (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) (eq a ha)),
    sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv] at size
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp size
