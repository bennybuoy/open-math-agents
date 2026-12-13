import OMAReductions.R_Erdos535_erdos_535_R1

/-!
Choose one exponent independently for each prime in the finite union of
supports. Give exponent j ≥ 1 probability 2^(-j), assigning unused mass
above k to a dummy outcome. Each integer survives with probability 2^(-k).
On the surviving family ordinary sunflowers suffice, since every prime
of the core occurs to its full exponent in every member.
-/

namespace OMA.R_Erdos535_erdos_535_R1_H1_R1

open Erdos535

/-- Ordinary sunflower conjecture for an indexed family of rank at most k. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k : ℕ) (B : Finset ℕ) (F : ℕ → Finset ℕ),
      Set.InjOn F (B : Set ℕ) → (∀ a ∈ B, (F a).card ≤ k) →
      C ^ k < (B.card : ℝ) →
      ∃ S ⊆ B, S.card = r ∧ ∃ D : Finset ℕ,
        (S : Set ℕ).Pairwise (fun a b => F a ∩ F b = D)

/-- Finite averaging over assignments of exponents to primes. -/
def H2 : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ), AllBigOmega k A →
    ∃ (B : Finset ℕ) (e : ℕ → ℕ), B ⊆ A ∧
      (A.card : ℝ) ≤ 2 ^ k * (B.card : ℝ) ∧
      ∀ a ∈ B, ∀ p ∈ a.primeFactors, a.factorization p = e p

/-- For two positive integers with prescribed exponents, the common
support determines the gcd as a unitary divisor of the first integer. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (e : ℕ → ℕ), 1 ≤ a → 1 ≤ b →
    (∀ p ∈ a.primeFactors, a.factorization p = e p) →
    (∀ p ∈ b.primeFactors, b.factorization p = e p) →
    let d := ∏ p ∈ a.primeFactors ∩ b.primeFactors, p ^ e p
    Nat.gcd a b = d ∧ ∃ q, a = d * q ∧ Nat.gcd q d = 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos535_erdos_535_R1.H1 := by
  intro flower thin unitary r hr
  obtain ⟨C, hC, bound⟩ := flower r hr
  refine ⟨2 * C, by linarith, ?_⟩
  intro k A hA free
  obtain ⟨B, e, sub, size, he⟩ := thin k A hA
  rw [mul_pow]
  apply size.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have inj : Set.InjOn Nat.primeFactors (B : Set ℕ) := by
    intro a ha b hb hab
    apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (hA a (sub ha)).1)
      (Nat.ne_of_gt (hA b (sub hb)).1)
    intro p
    by_cases hp : p ∈ a.primeFactors
    · exact (he a ha p hp).trans (he b hb p (hab ▸ hp)).symm
    · have hq : p ∉ b.primeFactors := hab ▸ hp
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp hq
      exact hp.trans hq.symm
  have rank : ∀ a ∈ B, a.primeFactors.card ≤ k := by
    intro a ha
    rw [← (hA a (sub ha)).2, ArithmeticFunction.cardFactors_apply,
      ← Nat.toFinset_factors, List.card_toFinset]
    exact a.primeFactorsList.dedup_sublist.length_le
  by_contra! h
  obtain ⟨S, hSB, hSr, D, pair⟩ := bound k B Nat.primeFactors inj rank h
  let d := ∏ p ∈ D, p ^ e p
  have aux : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Nat.gcd a b = d ∧ ∃ q, a = d * q ∧ Nat.gcd q d = 1 := by
    intro a ha b hb hab
    have hu := unitary a b e (hA a (sub (hSB ha))).1 (hA b (sub (hSB hb))).1
      (he a (hSB ha)) (he b (hSB hb))
    rw [pair ha hb hab] at hu
    exact hu
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  apply free S (hSB.trans sub) hSr
  refine ⟨d, ?_, fun a ha b hb hab => (aux a ha b hb hab).1, ?_⟩
  · rw [← (aux x hx y hy hxy).1]
    exact Nat.gcd_pos_of_pos_left _ (hA x (sub (hSB hx))).1
  · intro a ha
    by_cases hax : a = x
    · subst a
      exact (aux x hx y hy hxy).2
    exact (aux a ha x hx hax).2

end OMA.R_Erdos535_erdos_535_R1_H1_R1
