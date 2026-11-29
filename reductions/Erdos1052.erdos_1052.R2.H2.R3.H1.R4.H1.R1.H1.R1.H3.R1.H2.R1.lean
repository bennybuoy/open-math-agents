import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1

/-! Recover each order fiber from the odd parts of the balance on its complement. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R1

open scoped Classical

-- Remove the prime pairs and cancel their partners in the balance equation.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ d : ℕ, ∃ T : Finset ℕ,
      let M := ordCompl[2] (u * ∏ r ∈ T, (1+r)) / ordCompl[2] ((2*b) * ∏ r ∈ T, r)
      let P := M.primeFactors
      let Q := P.image (fun p => (1+p)/2)
      let V := T ∪ P ∪ Q
      ((S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).filter (fun p => orderOf (2 : ZMod p) = d)) = P ∧ V = S ∧
      M = ∏ p ∈ P, p ∧
      Disjoint T (P ∪ Q) ∧ Disjoint P Q ∧
      5 ≤ a ∧ 4 ≤ V.card ∧ V ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ V, p.Prime ∧ ¬ p ∣ b) ∧
      (∀ p ∈ P, orderOf (2 : ZMod p) = d ∧
        p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧
        let q := (1+p)/2
        1+p = 2*q ∧ q = ordCompl[2] (1+p) ∧ 3 < q ∧
        q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1+q) = 1) ∧
      (u * ∏ r ∈ T, (1+r)) * (∏ q ∈ Q, (2*(1+q))) =
        ((2*b) * ∏ r ∈ T, r) * M

-- Bound the number of prime factors of the squarefree residual denominator.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (t d : ℕ) (T : Finset ℕ),
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let M := ordCompl[2] (u * ∏ r ∈ T, (1+r)) / ordCompl[2] ((2*b) * ∏ r ∈ T, r)
      let P := M.primeFactors
      let Q := P.image (fun p => (1+p)/2)
      let V := T ∪ P ∪ Q
      M = ∏ p ∈ P, p →
      Disjoint T (P ∪ Q) → Disjoint P Q →
      5 ≤ a → 4 ≤ V.card → V ⊆ Finset.Icc 3 u →
      (∀ p ∈ V, p.Prime ∧ ¬ p ∣ b) →
      (∀ p ∈ P, orderOf (2 : ZMod p) = d ∧
        p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧
        let q := (1+p)/2
        1+p = 2*q ∧ q = ordCompl[2] (1+p) ∧ 3 < q ∧
        q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1+q) = 1) →
      (u * ∏ r ∈ T, (1+r)) * (∏ q ∈ Q, (2*(1+q))) =
        ((2*b) * ∏ r ∈ T, r) * M →
      P.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro remove bound c hc hpow
  obtain ⟨K, hK⟩ := bound c hc hpow
  refine ⟨K, ?_⟩
  intro t S a b u ha hs hsub hp he d
  obtain ⟨T, hf, _, hM, hT, hPQ, hsize, hcard, hinc, hprime, hpair, hbal⟩ :=
    remove c hc hpow t S ha hs hsub hp he d
  rw [hf]
  exact hK t d T hM hT hPQ hsize hcard hinc hprime hpair hbal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R1
