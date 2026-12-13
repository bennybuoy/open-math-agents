import OMAReductions.R_Erdos412_erdos_412_R1

/-!
Strict growth makes every component of the divisor-sum graph have a least
vertex with no incoming edge. Among these sources we can also discard any
whose first image has already occurred at a smaller input. For the remaining
sources it suffices to find a merger with any earlier source. At a first
merger the two incoming edges have distinct tails, so the search can be
restricted to collisions of the ordinary divisor sum.
-/

namespace OMA.R_Erdos412_erdos_412_R1_H2_R2

open ArithmeticFunction.sigma

/-- The divisors 1 and n give strict growth above 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n < σ 1 n

/-- A source above 2 with a new first image eventually supplies one side
of a divisor-sum collision, the other side coming from an earlier source. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∀ a : ℕ, 2 ≤ a → σ 1 a ≠ n) →
    (∀ a : ℕ, 2 ≤ a → a < n → σ 1 a ≠ σ 1 n) →
    ∃ m i j : ℕ, 2 ≤ m ∧ m < n ∧ (∀ a : ℕ, 2 ≤ a → σ 1 a ≠ m) ∧
      (σ 1)^[i] n ≠ (σ 1)^[j] m ∧
      σ 1 ((σ 1)^[i] n) = σ 1 ((σ 1)^[j] m)

theorem main : H1 → H2 → OMA.R_Erdos412_erdos_412_R1.H2 := by
  intro growth collision n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases base : n = 2
    · exact ⟨0, 0, base⟩
    by_cases src : ∀ a : ℕ, 2 ≤ a → σ 1 a ≠ n
    · by_cases fresh : ∀ a : ℕ, 2 ≤ a → a < n → σ 1 a ≠ σ 1 n
      · obtain ⟨m, i, j, hm, lt, _, _, eq⟩ := collision n (by omega) src fresh
        obtain ⟨u, v, e⟩ := ih m lt hm
        refine ⟨u + (i + 1), (j + 1) + v, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_succ_apply', eq,
          ← Function.iterate_succ_apply' (σ 1) j m, ← Function.iterate_add_apply,
          Nat.add_comm u, Function.iterate_add_apply, e, Function.iterate_add_apply]
      · push Not at fresh
        obtain ⟨a, ha, lt, eq⟩ := fresh
        obtain ⟨u, v, e⟩ := ih a lt ha
        refine ⟨u + 1, v + 1, ?_⟩
        rw [Function.iterate_succ_apply, ← eq, ← Function.iterate_succ_apply,
          Function.iterate_succ_apply', e, Function.iterate_succ_apply']
    · push Not at src
      obtain ⟨a, ha, eq⟩ := src
      obtain ⟨u, v, e⟩ := ih a (eq ▸ growth a ha) ha
      refine ⟨u, v + 1, ?_⟩
      rw [← eq, ← Function.iterate_succ_apply, Function.iterate_succ_apply', e,
        Function.iterate_succ_apply']

end OMA.R_Erdos412_erdos_412_R1_H2_R2
