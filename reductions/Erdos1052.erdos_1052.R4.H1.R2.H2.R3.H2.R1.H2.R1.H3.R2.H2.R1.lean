import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2

/-! Split square divisors of shifted primes using the parity of the source exponent. -/

open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1

/-- Occupied bands of primes repeated in the unitary divisor sum. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p^2 ∣ 2*n)).image Nat.log2).card ≤ A

/-- Outside the repeated part, bound the square divisors of the product
of successors of the even-exponent sources. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => ¬ p^2 ∣ 2*n ∧
      p^2 ∣ ∏ q ∈ n.primeFactors.filter (fun r => Even (n.factorization r)), (1+q))).image
        Nat.log2).card ≤ B

lemma succ_dvd_one_add_pow_odd {q e : ℕ} (hq : 1 ≤ q) (he : Odd e) :
    q + 1 ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    simp [add_comm]
  | succ k ih =>
    have hstep : 1 + q ^ (2 * (k + 1) + 1) =
        (q - 1) * (q + 1) * q ^ (2 * k + 1) + (1 + q ^ (2 * k + 1)) := by
      have hsq : (q - 1) * (q + 1) + 1 = q ^ 2 := by
        zify [hq]
        ring
      have hpow : q ^ (2 * (k + 1) + 1) = q ^ 2 * q ^ (2 * k + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← hsq]
      ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left (q + 1) (q - 1)) _) ih

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A+B, fun n hn => ?_⟩
  apply le_trans _ (Nat.add_le_add (ha n hn) (hb n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro b h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨pm, q, qm, sq⟩ := Finset.mem_filter.mp hp
  by_cases repeated : p^2 ∣ 2*n
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨pm,repeated⟩))
  · have ev : Even (n.factorization q) := by
      by_contra ne
      have dvd := succ_dvd_one_add_pow_odd (q := q) (Nat.prime_of_mem_primeFactors qm).one_lt.le
        (Nat.not_even_iff_odd.mp ne)
      apply repeated
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact sq.trans ((by simpa only [Nat.add_comm q 1] using dvd :
        1+q ∣ 1+q^n.factorization q).trans (Finset.dvd_prod_of_mem _ qm))
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨pm, repeated, sq.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨qm,ev⟩))⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
