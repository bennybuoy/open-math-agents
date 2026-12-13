import OMAReductions.R_Erdos663_erdos_663_R2

/-!
Count primes in a common window up to twice log n. The prime number theorem
gives the lower count in each smaller window. The arithmetic conjecture is
a uniform upper bound on the number of distinct prime divisors in the full
window, even when these divisors leave gaps among the very smallest primes.
-/

namespace OMA.R_Erdos663_erdos_663_R2_H2_R1

/-- Lower half of the prime number theorem along logarithmic cutoffs. -/
def H1 : Prop :=
  ∀ a b : ℝ, 1 < a → a < b → b ≤ 2 →
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      a * Real.log n / Real.log (Real.log n) <
        (((Finset.range (⌈2 * Real.log n⌉₊)).filter
          (fun p : ℕ => p.Prime ∧ (p : ℝ) < b * Real.log n)).card : ℝ)

/-- At most (1+o(1)) log n / log log n distinct primes below twice log n
divide a fixed length block of consecutive integers. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ a : ℝ, 1 < a →
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (((Finset.range (⌈2 * Real.log n⌉₊)).filter
        (fun p : ℕ => p.Prime ∧ p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i))).card : ℝ)
        ≤ a * Real.log n / Real.log (Real.log n)

theorem main : H1 → H2 → OMA.R_Erdos663_erdos_663_R2.H2 := by
  classical
  intro hcount hdiv k hk j
  let b : ℝ := 1 + 1 / ((j : ℝ) + 1)
  have hb : 1 < b := by unfold b; exact lt_add_of_pos_right _ (by positivity)
  have hb' : b ≤ 2 := by
    have h : 1 / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < j + 1)).2 (by simp)
    unfold b
    linarith
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨M, hM⟩ := hcount a b ha hab hb'
  obtain ⟨N, hN⟩ := hdiv k hk a ha
  refine ⟨max M N, ?_⟩
  intro n hn
  let P := ∏ i ∈ Finset.Icc 1 k, (n + i)
  have hex : ∃ p : ℕ, (p.Prime ∧ ¬ p ∣ P) ∧ (p : ℝ) < b * Real.log n := by
    by_contra h
    apply (not_lt_of_ge (hN n (le_of_max_le_right hn)))
    refine lt_of_lt_of_le (hM n (le_of_max_le_left hn)) ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hr, hprime, hlt⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hr, hprime, ?_⟩
    by_contra hnd
    exact h ⟨p, ⟨hprime, hnd⟩, hlt⟩
  obtain ⟨p, hp, hlt⟩ := hex
  have he : ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P := ⟨p, hp⟩
  refine ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun r hr hd => Nat.find_min' he ⟨hr, hd⟩, ?_⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.find_min' he hp)) hlt

end OMA.R_Erdos663_erdos_663_R2_H2_R1
