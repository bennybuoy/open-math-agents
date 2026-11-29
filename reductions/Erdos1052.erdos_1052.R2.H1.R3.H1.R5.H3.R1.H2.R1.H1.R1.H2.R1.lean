import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1

/-! Count occupied indices by their largest prime factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1

open Finset Polynomial

/-- Bound the number of distinct large maximal prime factors of occupied indices. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime →
    ∀ Q : Finset ℕ, (∀ q ∈ Q, M + 2 < q ∧
      ∃ a ∈ ((r - 1) / 2).divisors, a.primeFactors.sup id = q ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) → Q.card ≤ B

/-- Bound the multiplicity of a prescribed large maximal prime factor. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime →
    ∀ q : ℕ, M + 2 < q → ∀ A : Finset ℕ,
      (∀ a ∈ A, a ∈ ((r - 1) / 2).divisors ∧ a.primeFactors.sup id = q ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) → A.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro distinct multiplicity J
  obtain ⟨L, C, hc⟩ := distinct J
  obtain ⟨K, D, hd⟩ := multiplicity J
  refine ⟨max L K, C * D, ?_⟩
  intro n hn four E size r re rp
  let f (a : ℕ) := a.primeFactors.sup id
  let A := ((r - 1) / 2).divisors.filter (fun a =>
    (∃ q ∈ a.primeFactors, max L K + 2 < q) ∧
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E)
  change A.card ≤ C * D
  have large (a) (ha : a ∈ A) : max L K + 2 < f a := by
    obtain ⟨q, hq, lt⟩ := (mem_filter.mp ha).2.1
    exact lt_of_lt_of_le lt (le_sup (f := id) hq)
  have count : (A.image f).card ≤ C := by
    apply hc n hn four E size r re rp
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    exact ⟨by have := large a ha; omega, a, (mem_filter.mp ha).1, rfl,
      (mem_filter.mp ha).2.2⟩
  calc
    A.card = ∑ q ∈ A.image f, (A.filter (fun a => f a = q)).card := by
      exact card_eq_sum_card_image f A
    _ ≤ ∑ _q ∈ A.image f, D := by
      apply sum_le_sum
      intro q hq
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
      apply hd n hn four E size r re rp (f b) (by have := large b hb; omega)
      intro a ha
      obtain ⟨ha, eq⟩ := mem_filter.mp ha
      exact ⟨(mem_filter.mp ha).1, eq, (mem_filter.mp ha).2.2⟩
    _ = (A.image f).card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D count

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1
