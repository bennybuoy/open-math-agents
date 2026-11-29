import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2

/-! Separate Mersenne prime divisors of the base factors and of support successors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1

open scoped BigOperators Classical

-- Mersenne prime divisors of the two prime-power successor factors.
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e →
    ∃ C : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      (u.primeFactors.filter (fun p => ∃ m : ℕ, p + 1 = 2 ^ m)).card ≤ C

-- Count distinct Mersenne divisors supplied by non-power-of-two successors.
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (((S.filter (fun s => ¬ ∃ m : ℕ, s + 1 = 2 ^ m)).biUnion
        (fun s => (1 + s).primeFactors)).filter
        (fun p => ∃ m : ℕ, p + 1 = 2 ^ m)).card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro hbase hsucc q e hq h5 he hqe hmod hsq
  obtain ⟨C, hC⟩ := hbase q e hq h5 he
  obtain ⟨D, hD⟩ := hsucc q e hq h5 he hqe hmod hsq
  refine ⟨C + D, ?_⟩
  intro a S
  dsimp only
  intro ha ho h3 h3a hres hc hsub hp hbal
  let b := 2 ^ a * q ^ e
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let M := fun p : ℕ => ∃ m : ℕ, p + 1 = 2 ^ m
  let A := u.primeFactors.filter M
  let B := ((S.filter (fun s => ¬ M s)).biUnion (fun s => (1 + s).primeFactors)).filter M
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have incl : S.filter M ⊆ A ∪ B := by
    intro p h
    obtain ⟨hpS, hm⟩ := Finset.mem_filter.mp h
    have pp := (hp p hpS).1
    have pne : p ≠ 2 := by
      have := (Finset.mem_Icc.mp (hsub hpS)).1
      omega
    have hd : p ∣ u * ∏ s ∈ S, (1 + s) := by
      rw [show u * (∏ s ∈ S, (1 + s)) = _ from hbal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
    rcases pp.dvd_mul.mp hd with hpu | hprod
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, hpu, hu⟩, hm⟩)
    · obtain ⟨s, hs, hd⟩ := (pp.prime.dvd_finsetProd_iff (fun s : ℕ => 1 + s)).mp hprod
      have hn : ¬ M s := by
        rintro ⟨m, heq⟩
        rw [Nat.add_comm, heq] at hd
        exact pne ((Nat.dvd_prime Nat.prime_two).mp (pp.prime.dvd_of_dvd_pow hd) |>.resolve_left pp.ne_one)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hs, hn⟩, Nat.mem_primeFactors.mpr ⟨pp, hd, by omega⟩⟩, hm⟩)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hC a ha) (hD a S ha ho h3 h3a hres hc hsub hp hbal)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1
