import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3

namespace OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R2

open EuclideanGeometry
open scoped Classical

-- Charge each heavy pair to its first edge. A four-point line supports
-- twelve ordered edges, each with at most |S| choices of final endpoint.
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (t : ℝ), 0 < t → NonCollinearFor 5 (S : Set ℝ²) →
    t * (((S ×ˢ S).filter (fun e =>
        t * (S.card : ℝ) ≤ ((S.filter (fun b =>
          e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
          line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, e.1, b] ≠ line[ℝ, b, e.2])).card : ℝ))).card : ℝ) ≤ 12 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ)

-- Local geometric core. The additive constant covers small sets.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℝ², S.Nonempty →
    NonCollinearFor 5 (S : Set ℝ²) → ∃ x ∈ S, ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | x ∈ L}.ncard : ℝ) ≤ ε * S.card + C

-- Lines avoiding the erased point survive with all four witnesses.
def H3 : Prop :=
  ((linesWithPointsFor 4 (↑(∅ : Finset ℝ²) : Set ℝ²)).ncard : ℝ) = 0 ∧ ∀ (S : Finset ℝ²) (x : ℝ²), x ∈ S →
    NonCollinearFor 5 (S : Set ℝ²) →
    NonCollinearFor 5 (↑(S.erase x) : Set ℝ²) ∧
    ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ((linesWithPointsFor 4 (↑((S.erase x) : Finset ℝ²) : Set ℝ²)).ncard : ℝ) + ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | x ∈ L}.ncard : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R21_H2_R3.H1 := by
  intro charge localBound deletion t d ht hd
  let ε := t * d / 36
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC, low⟩ := localBound ε he
  have bound (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ (ε * S.card + C) * S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with h | h
      · subst S
        rw [deletion.1, Finset.card_empty, Nat.cast_zero, mul_zero]
      obtain ⟨x, hx, small⟩ := low S h cap
      obtain ⟨cap', cost⟩ := deletion.2 S x hx cap
      have step := ih (S.erase x) (Finset.erase_ssubset hx) cap'
      have size : ((S.erase x).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hx
      apply cost.trans
      apply (add_le_add step small).trans
      rw [← size]
      nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (S.erase x).card)]
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, ?_⟩
  intro S large cap
  have h : C < (S.card : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast large))
  have pos : 0 < (S.card : ℝ) := pos_of_mul_pos_left (hC.trans_lt h) he.le
  apply lt_of_mul_lt_mul_left _ ht.le
  apply (charge S t ht cap).trans_lt
  apply (mul_le_mul_of_nonneg_left (bound S cap) (by norm_num : (0 : ℝ) ≤ 12)).trans_lt
  have gap := mul_lt_mul_of_pos_right h pos
  unfold ε at *
  nlinarith [mul_pos (mul_pos ht hd) (sq_pos_of_pos pos)]

end OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R2
