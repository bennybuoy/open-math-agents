import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3

namespace OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R3

open EuclideanGeometry
open scoped Classical

-- Each lost four-point line costs twelve ordered pairs and supplies three
-- neighbors of the deleted point. Lines avoiding that point survive.
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    let T := S.erase p
    NonCollinearFor 5 (T : Set ℝ²) ∧
    (∑ b ∈ S, ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)) ≤
      (∑ b ∈ T, ((T.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ)) +
      4 * ((S.filter (fun a => a ≠ p ∧
        line[ℝ, a, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)

-- It suffices to rule out uniformly positive minimum relative degree.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, ((S.filter (fun a => a ≠ p ∧
        line[ℝ, a, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ ε * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16_H2_R3.H2 := by
  intro loss low t ht
  obtain ⟨N, hN⟩ := low (t ^ 2 / 8) (by positivity)
  let d := fun (S : Finset ℝ²) (b : ℝ²) => ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)
  have bound (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
      (∑ b ∈ S, d S b) ≤ (N : ℝ) ^ 2 + t ^ 2 / 2 * (S.card : ℝ) ^ 2 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases big : N ≤ S.card
      · obtain ⟨p, hp, small⟩ := hN S big cap
        obtain ⟨cap', step⟩ := loss S p hp cap
        have prev := ih (S.erase p) (Finset.erase_ssubset hp) cap'
        have one : 1 ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
        rw [Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.mpr ⟨p, hp⟩),
          Nat.cast_one] at prev
        change d S p ≤ _ at small
        change (∑ b ∈ S, d S b) ≤ (∑ b ∈ S.erase p, d (S.erase p) b) + 4 * d S p at step
        linarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr one)]
      · have hn : (S.card : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge big)
        calc
          _ ≤ ∑ _b ∈ S, (S.card : ℝ) := by
            apply Finset.sum_le_sum
            intro b _
            unfold d
            exact_mod_cast Finset.card_filter_le _ _
          _ = (S.card : ℝ) ^ 2 := by simp [nsmul_eq_mul, sq]
          _ ≤ (N : ℝ) ^ 2 := by gcongr
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) * N / t)
  refine ⟨M, ?_⟩
  intro S hS cap
  have large := (div_lt_iff₀ ht).mp (hM.trans_le (show (M : ℝ) ≤ S.card by exact_mod_cast hS))
  have pos : 0 < t * (S.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let B := S.filter (fun b => t * S.card < d S b)
  change (B.card : ℝ) ≤ t * S.card
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _b ∈ B, t * (S.card : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ b ∈ B, d S b := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2.le
    _ ≤ ∑ b ∈ S, d S b := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (by intros; unfold d; positivity)
    _ ≤ _ := by
      have hsq := pow_le_pow_left₀ (by positivity) large.le 2
      linarith [bound S cap, sq_nonneg (N : ℝ)]

end OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R3
