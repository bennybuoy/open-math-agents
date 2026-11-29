import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R2

-- Each shared prime power comes from a single repeated odd prime of n.
def H1 : Prop :=
  ∀ (R : Finset ℕ) (e : ℕ → ℕ), (∀ r ∈ R, r.Prime) →
    ∀ (t B : ℕ), 0 < t →
    (∀ r ∈ R, r ^ min (e r) (t.factorization r) ≤ B) →
    Nat.gcd (∏ r ∈ R, r ^ e r) t ∣ B.factorial

-- Bound the contribution of one repeated prime to a simple prime's successor.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    4 ≤ S.card → ∀ p ∈ S, ∀ r ∈ n.primeFactors,
      r ≠ 2 → n.factorization r ≠ 1 →
      r ^ min (n.factorization r) ((p + 1).factorization r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H3 := by
  intro hfac hlocal heuler _
  obtain ⟨B, hB⟩ := hlocal
  refine ⟨B.factorial, ?_⟩
  intro n hn
  dsimp only
  intro hcard p hp
  obtain ⟨hnpos, hprod⟩ := heuler n hn
  apply Nat.le_of_dvd (Nat.factorial_pos B)
  apply hfac _ _ _ _ _ (Nat.succ_pos p)
  · intro r hr
    obtain ⟨hrn, hodd, he⟩ := Finset.mem_filter.mp hr
    exact hB n hnpos hprod hcard p hp r hrn hodd he
  · intro r hr
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R2
