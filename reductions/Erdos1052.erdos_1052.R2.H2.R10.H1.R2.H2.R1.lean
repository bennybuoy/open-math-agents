import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H2_R1

/-- Extend a given chain until its endpoint divides the external factor.
The balance assumption here only requires a divisibility of products. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (b : ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (∏ p ∈ P, p) ∣ b * (∏ p ∈ P, (p+1)) →
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f i ∣ f (i+1)+1) →
      ∃ (m : ℕ) (g : ℕ → ℕ), n ≤ m ∧ (∀ i ≤ n, g i = f i) ∧
        (∀ i ≤ m, g i ∈ P) ∧ (∀ i < m, g i ∣ g (i+1)+1) ∧ g m ∣ b

/-- Bound chains traced back from prime divisors of the binary component. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ (m : ℕ) (g : ℕ → ℕ), g m ∣ 2^a+1 → (∀ i ≤ m, g i ∈ P) →
      (∀ i < m, g i ∣ g (i+1)+1) → m ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2.H2 := by
  rintro extend ⟨L, bound⟩
  refine ⟨L, ?_⟩
  intro a P ha hp eqn n f inside edges
  have oddPrimes (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    exact ⟨(hp p h).1, fun e => (hp p h).2 (e ▸ Finset.mem_insert_self _ _)⟩
  have div : (∏ p ∈ P, p) ∣ ((2^a+1)*2^21)*(∏ p ∈ P, (p+1)) := by
    rw [eqn]
    exact dvd_mul_left _ _
  obtain ⟨m,g,hm,_,hg,he,hd⟩ := extend P _ oddPrimes div n f inside edges
  obtain ⟨prime,ne⟩ := oddPrimes _ (hg m le_rfl)
  have endpoint : g m ∣ 2^a+1 := by
    rcases prime.dvd_mul.mp hd with h | h
    · exact h
    · exact (ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
        (prime.dvd_of_dvd_pow h))).elim
  exact hm.trans (bound a P ha hp eqn m g endpoint hg he)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H2_R1
