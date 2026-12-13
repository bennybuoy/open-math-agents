import OMAReductions.R_Erdos478_erdos_478_R1_H2_R3

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos478_erdos_478_R1_H2_R3.H1 := by
  intro p hp f m
  let S (n t : ℕ) := ∑ j ∈ range t, (-1 : ℝ)^j * (n.choose j : ℝ)
  have pascal (n t : ℕ) :
      S (n+1) (t+1) = (-1 : ℝ)^t * (n.choose t : ℝ) := by
    induction t with
    | zero => simp [S]
    | succ t ih =>
      unfold S at *
      rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
  have empty (t : ℕ) : S 0 (t+1) = 1 := by
    induction t with
    | zero => simp [S]
    | succ t ih =>
      unfold S at *
      rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (Nat.succ_pos t)]
      simp
  have point (n : ℕ) :
      S n (2*m) ≤ (if n = 0 then (1 : ℝ) else 0) ∧
      (if n = 0 then (1 : ℝ) else 0) ≤ S n (2*m+1) := by
    cases n with
    | zero =>
      rw [empty]
      cases m with
      | zero => simp [S]
      | succ m => rw [Nat.mul_succ, empty]; simp
    | succ n =>
      simp only [Nat.succ_ne_zero, if_false]
      constructor
      · cases m with
        | zero => simp [S]
        | succ m =>
          rw [Nat.mul_succ, pascal, pow_succ, pow_mul]
          simp
      · rw [pascal, pow_mul]
        simp
  let N (r : ZMod p) := ((Ico 1 p).filter (fun k => f k = r)).card
  have swap (t : ℕ) :
      (∑ j ∈ range t, (-1 : ℝ)^j * ((∑ r : ZMod p, ((N r).choose j : ℝ)) / p)) =
      (∑ r : ZMod p, S (N r) t) / p := by
    simp only [S, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
  have missing :
      ((univ.filter (fun r : ZMod p => ∀ k ∈ Ico 1 p, f k ≠ r)).card : ℝ) =
      ∑ r : ZMod p, if N r = 0 then (1 : ℝ) else 0 := by
    simp only [N, card_eq_zero, filter_eq_empty_iff, Ne, ← sum_filter]
    simp
  dsimp only
  rw [swap, swap, missing]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun r _ => (point (N r)).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun r _ => (point (N r)).2) (by positivity)⟩
