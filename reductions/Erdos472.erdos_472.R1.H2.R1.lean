import OMAReductions.R_Erdos472_erdos_472_R1

namespace OMA.R_Erdos472_erdos_472_R1_H2_R1

/-- Finite coverage by the seed alone, checkable by enumeration. -/
def H1 : Prop :=
  ∀ x : ℕ, x ≤ 200 → x.Prime →
    ∃ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ),
      (x + p - 1).Prime

/-- Lower sieve estimate after removing factors up to the fourth root of the endpoint. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let s : List ℕ := Nat.rec ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) (fun _ prev =>
      match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
      | some p => prev ++ [prev.getLastD 0 + p - 1]
      | none => prev) k
    let x := s.getLastD 0
    let a := s.toFinset.filter (fun p => x < (x + p - 1).minFac ^ 4)
    200 < x → Nat.sqrt x < 4 * a.card

/-- Upper estimate for composite survivors. The additive error permits even
all survivors to be composite when the sifted set is small. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let s : List ℕ := Nat.rec ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) (fun _ prev =>
      match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
      | some p => prev ++ [prev.getLastD 0 + p - 1]
      | none => prev) k
    let x := s.getLastD 0
    let a := s.toFinset.filter (fun p => x < (x + p - 1).minFac ^ 4)
    200 < x →
      400 * (a.filter (fun p => ¬ (x + p - 1).Prime)).card ≤
        396 * a.card + Nat.sqrt x

theorem main : H1 → H2 → H3 → OMA.R_Erdos472_erdos_472_R1.H2 := by
  intro small lower upper
  let L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
  refine ⟨L, by decide, by decide, by decide, ?_⟩
  let run : ℕ → List ℕ := fun k => Nat.rec ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) (fun _ prev =>
      match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
      | some p => prev ++ [prev.getLastD 0 + p - 1]
      | none => prev) k
  have inv (k : ℕ) : L ⊆ run k ∧ (run k |>.getLastD 0).Prime := by
    induction k with
    | zero => exact ⟨fun _ hp => hp, by change Nat.Prime 89; decide⟩
    | succ k ih =>
      have step : run (k + 1) = (match (run k).find? (fun p => decide (Nat.Prime ((run k).getLastD 0 + p - 1))) with
        | some p => run k ++ [(run k).getLastD 0 + p - 1]
        | none => run k) := rfl
      rw [step]
      generalize he : (run k).find? (fun p => decide (Nat.Prime ((run k).getLastD 0 + p - 1))) = r
      cases r with
      | none => exact ih
      | some p =>
        have hp := List.find?_some he
        simp only [decide_eq_true_eq] at hp
        constructor
        · exact fun _ h => List.mem_append_left _ (ih.1 h)
        · simpa using hp
  intro k
  let x := (run k).getLastD 0
  change ∃ p ∈ run k, (x + p - 1).Prime
  by_cases hx : x ≤ 200
  · obtain ⟨p, hp, h⟩ := small x hx (inv k).2
    exact ⟨p, (inv k).1 hp, h⟩
  let a := (run k).toFinset.filter (fun p => x < (x + p - 1).minFac ^ 4)
  have hl : Nat.sqrt x < 4 * a.card := lower k (by exact Nat.lt_of_not_ge hx)
  have hu : 400 * (a.filter (fun p => ¬ (x + p - 1).Prime)).card ≤
      396 * a.card + Nat.sqrt x := upper k (by exact Nat.lt_of_not_ge hx)
  by_contra h
  have eq : a.filter (fun p => ¬ (x + p - 1).Prime) = a := by
    apply Finset.filter_true_of_mem
    intro p hp hprime
    exact h ⟨p, List.mem_toFinset.mp (Finset.mem_filter.mp hp).1, hprime⟩
  rw [eq] at hu
  omega

end OMA.R_Erdos472_erdos_472_R1_H2_R1
