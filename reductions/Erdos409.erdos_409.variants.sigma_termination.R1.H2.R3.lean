import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1

/-!
A moving orbit stays strictly above the parabola i²/9. The large divisor
m / minFac m alone pays for the increase from one quadratic threshold
to the next. Thus a single crossing suffices, with no control required
on the rest of the orbit.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R3

def H1 : Prop :=
  ∀ m : ℕ, 1 < m →
    (∑ d ∈ m.divisors, d) - 1 = m ∨
    ∃ q : ℕ, m ≤ q ^ 2 ∧ m + q ≤ (∑ d ∈ m.divisors, d) - 1

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ i : ℕ,
    9 * (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ i ^ 2

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H2 := by
  intro step cross n hn
  let f : ℕ → ℕ := fun m => (∑ d ∈ m.divisors, d) - 1
  change ∃ B : ℕ, ∀ i : ℕ, f^[i] n ≤ B
  by_contra unbounded
  obtain ⟨k, hk⟩ := cross n hn
  have growth (i : ℕ) : 1 < f^[i] n ∧ i ^ 2 < 9 * f^[i] n := by
    induction i with
    | zero => simp [hn, show 0 < n by omega]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases step _ ih.1 with fixed | ⟨q, hq, jump⟩
      · exfalso
        apply unbounded
        refine ⟨∑ j ∈ Finset.range (i + 1), f^[j] n, fun j => ?_⟩
        have early (a : ℕ) (ha : a ≤ i) :
            f^[a] n ≤ ∑ b ∈ Finset.range (i + 1), f^[b] n :=
          Finset.single_le_sum (f := fun b => f^[b] n) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        by_cases h : j ≤ i
        · exact early j h
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
        rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed
          (show f (f^[i] n) = f^[i] n from fixed)]
        exact early i le_rfl
      · change f^[i] n + q ≤ f (f^[i] n) at jump
        have hi := ih.2
        have small : i < 3 * q := by
          by_contra! h
          nlinarith [Nat.pow_le_pow_left h 2]
        constructor
        · have := ih.1
          omega
        · nlinarith
  exact (Nat.not_le_of_gt (growth k).2) hk

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R3
