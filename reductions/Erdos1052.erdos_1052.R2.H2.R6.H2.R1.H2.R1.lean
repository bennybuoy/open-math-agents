import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, let b := 2 ^ a * c
                       let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
                       ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
                         (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
                         u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p → S.card ≤ K

def H2 : Prop :=
  ∀ (t : ℚ) (K : ℕ),
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (1 + 1 / (2 : ℚ)^a) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = t}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1.H2 := by
  intro bound finiteSupport c hc powerful hthree hmass
  obtain ⟨K, hK⟩ := bound c hc powerful hthree hmass
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  apply (finiteSupport (2 / ((U : ℚ) / c)) K).subset
  rintro a ⟨ha, S, hcard, hsub, hp, E⟩
  have hsize := hK a S ha hcard hsub hp E
  have ha0 : 0 < a := by omega
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using E
  have hpos : ∀ p ∈ S, 0 < p := fun p h => (hp p h).1.pos
  refine ⟨S, hsize, hpos, ?_⟩
  have hu : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  have hratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' hpos hb
  apply (eq_div_iff (div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hc.pos.ne'))).mpr
  calc
    _ = (1 + 1 / (2 : ℚ)^a) * ((U : ℚ) / c) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) := by ring
    _ = 2 := hratio

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1
