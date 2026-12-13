import OMAReductions.R_Erdos839_erdos_839_parts_i_R1

namespace OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R1

-- The n gaps telescope to at most 2*C*n. At least half are at most
-- 4*C, so one positive gap occurs at least n/(8*C) times.
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (C n : ℕ), StrictMono a → 0 < C → 0 < n →
    a (2 * n) ≤ 2 * C * n →
    ∃ d : ℕ, 0 < d ∧ d ≤ 4 * C ∧
      n ≤ 8 * C * ((Finset.Ico n (2 * n)).filter
        (fun i : ℕ => a (i + 1) = a i + d ∧ a (i + 1) ≤ 2 * C * n)).card

-- Finite obstruction. Only the positions witnessing the popular gap
-- have a prescribed height bound. The gap may vary with the scale.
def H2 : Prop :=
  ∀ C N : ℕ, 0 < C → 0 < N → ∃ B : ℕ, N ≤ B ∧
    ∀ a : ℕ → ℕ, 0 < a 0 →
      (∀ i : ℕ, i < 2 * B → a i < a (i + 1)) →
      (∀ n : ℕ, N ≤ n → n ≤ B →
        ∃ d : ℕ, 0 < d ∧ d ≤ 4 * C ∧
          n ≤ 8 * C * ((Finset.Ico n (2 * n)).filter
            (fun i : ℕ => a (i + 1) = a i + d ∧ a (i + 1) ≤ 2 * C * n)).card) →
      ∃ i j k : ℕ, j ≤ k ∧ k < i ∧ i ≤ 2 * B ∧
        a i = ∑ l ∈ Finset.Ico j (k + 1), a l

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R1.H2 := by
  intro hcount hfinite S hzero hone hinc hfree M N
  let a : ℕ → ℕ := fun i => S (i + 1) - S i
  have ha : StrictMono a := strictMono_nat_of_lt_succ hinc
  have hp : 0 < a 0 := by simp [a, hzero]; omega
  have hs : Monotone S := by
    apply monotone_nat_of_le_succ
    intro i
    have hi := hp.trans_le (ha.monotone (Nat.zero_le i))
    unfold a at hi
    omega
  by_contra! hb
  obtain ⟨B, _, hB⟩ := hfinite (M + 1) (N + 1) (by omega) (by omega)
  have patterns := hB a hp (fun i _ => hinc i)
  obtain ⟨i, j, k, hj, hk, _, he⟩ := patterns (by
    intro n hn _
    apply hcount a (M + 1) n ha (by omega) (by omega)
    exact (hb (2 * n) (by omega)).trans (by nlinarith))
  apply hfree i j k hj hk
  change a i = _
  rw [he]
  have ht : (∑ l ∈ Finset.Ico j (k + 1), a l) + S j = S (k + 1) := by
    clear hk he
    induction k, hj using Nat.le_induction with
    | base =>
      simp [a, Nat.sub_add_cancel (hs (Nat.le_succ j))]
    | succ k hj ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      rw [add_right_comm, ih]
      exact Nat.add_sub_of_le (hs (Nat.le_succ (k + 1)))
  omega

end OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R1
