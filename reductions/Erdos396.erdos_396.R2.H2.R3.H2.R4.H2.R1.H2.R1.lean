import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R1 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1

open Finset

-- Count survivors by inclusion-exclusion, allowing arbitrary overlapping events.
def H1 : Prop :=
  ∀ (U P : Finset ℕ) (E : ℕ → Finset ℕ),
    (((U.filter fun t => ∀ p ∈ P, t ∉ E p).card : ℤ)) =
      ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card *
        ((U.filter fun t => ∀ p ∈ S, t ∈ E p).card : ℤ)

-- The intersection sums only involve primes at most M * T.
def H2 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ,
      let P := (range (M * T + 1)).filter fun p => p.Prime ∧ B < p
      let E := fun p => (range T).filter fun t =>
        (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
        ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j
      (((k + 1) * (T / B + Nat.sqrt (M * T) + 1) : ℕ) : ℤ) <
        ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card *
          (((range T).filter fun t => ∀ p ∈ S, t ∈ E p).card : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1.H2 := by
  classical
  intro count estimate k
  obtain ⟨B, hkB, hM⟩ := estimate k
  refine ⟨B, hkB, ?_⟩
  intro M hkM hs
  obtain ⟨T, hT⟩ := hM M hkM hs
  dsimp only at hT
  rw [← count] at hT
  refine ⟨T, _, filter_subset _ _, by exact_mod_cast hT, ?_⟩
  intro t ht p hp hBp i hik hd
  obtain ⟨ht, hsurv⟩ := mem_filter.mp ht
  have hlt := mem_range.mp ht
  have hlo : M ≤ M * (t + 1) := by
    simpa using Nat.mul_le_mul_left M (show 1 ≤ t + 1 by omega)
  have hhi := Nat.mul_le_mul_left M (show t + 1 ≤ T by omega)
  have hpos : 0 < M * (t + 1) - 1 - i := by omega
  have hbound := Nat.le_of_dvd hpos hd
  have havoid := hsurv p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hBp⟩)
  by_contra! hfail
  exact havoid (mem_filter.mpr ⟨ht, ⟨i, hik, hd⟩, hfail⟩)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
