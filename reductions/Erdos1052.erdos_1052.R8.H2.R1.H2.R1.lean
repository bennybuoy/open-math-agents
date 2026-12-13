import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1

/-!
For fixed support size, list the maximal prime powers as a tuple.
Even allowing arbitrary positive entries, the equation for unitary perfection
defines an antichain by strict decrease of the product of the factors 1 + 1/x.
Dickson's lemma then gives a finite set of possible products. This leaves
only a uniform bound on support size in the odd valuation regime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R8_H2_R1

/-- A purely multiplicative rigidity statement, proved below. -/
def H1 : Prop :=
  ∀ k : ℕ, IsAntichain (· ≤ ·) {x : Fin k → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}

/-- Bound the number of distinct primes, allowing arbitrary exponents. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ padicValNat 2 n → Odd (padicValNat 2 n) → n.primeFactors.card ≤ B

theorem rigidity : H1 := by
  intro k x hx y hy hne hle
  obtain ⟨px, ex⟩ := hx
  obtain ⟨py, ey⟩ := hy
  have hs : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hs
  have h : (∏ i, (1 + y i) * x i) < ∏ i, (1 + x i) * y i := by
    refine Finset.prod_lt_prod (fun i _ => Nat.mul_pos (by omega) (px i)) ?_ ?_
    · intro i _
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y i)]
      exact Nat.add_le_add_right (hle i) _
    · exact ⟨j, mem_univ _, by nlinarith⟩
  rw [prod_mul_distrib, prod_mul_distrib, ex, ey] at h
  exact (lt_irrefl _) (h.trans_eq (by ring))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R1.H2 := by
  intro ha hb
  obtain ⟨B, hB⟩ := hb
  let tuples := fun k : ℕ => {x : Fin k → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}
  have hf : (⋃ k ∈ Set.Iic B, (fun x : Fin k → ℕ => ∏ i, x i) '' tuples k).Finite :=
    (Set.finite_Iic B).biUnion fun k _ =>
      (WellQuasiOrderedLE.finite_of_isAntichain (ha k)).image _
  apply hf.subset
  rintro n ⟨hn, h7, ho, _⟩
  refine Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hB n hn h7 ho, ?_⟩
  let e := n.primeFactors.equivFin.symm
  let x := fun i => (e i).val ^ n.factorization (e i).val
  have reindex (f : ℕ → ℕ) :
      (∏ i, f (e i).val) = ∏ p ∈ n.primeFactors, f p := by
    rw [← Finset.prod_attach n.primeFactors f]
    exact Fintype.prod_equiv e _ _ (fun i => rfl)
  have hx : (∏ i, x i) = n :=
    (reindex (fun p => p ^ n.factorization p)).trans (prod_primeFactors_pow_self hn.2.ne')
  refine ⟨x, ⟨?_, ?_⟩, hx⟩
  · intro i
    exact pow_pos (Nat.mem_primeFactors.mp (e i).property).1.pos _
  · rw [hx]
    exact (reindex (fun p => 1 + p ^ n.factorization p)).trans (prod_eq_two_mul hn)

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1
