import OMAReductions.R_Erdos101_erdos_101_R17_H2_R4

/-!
# Peeling points of small rich degree

A line destroyed by deleting x costs twelve ordered pairs and contributes
three neighbors of x. Iterating this local accounting down to a bounded
remainder converts a minimum degree estimate into a global pair bound.
One spoke then suffices to control the certified stars.
-/

namespace OMA.R_Erdos101_erdos_101_R17_H2_R4_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Local deletion bound, counting ordered pairs on lines through x. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ x ∈ S,
    ((S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤ (((S.erase x) ×ˢ (S.erase x)).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 ((S.erase x) : Set ℝ²))).card + 4 * (S.filter (fun y => y ≠ x ∧ line[ℝ, y, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card

/-- Only a single point of small rich degree is required in each large set. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) → ∃ x ∈ S, ((S.filter (fun y => y ≠ x ∧ line[ℝ, y, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ ε * S.card

lemma peel (hd : H1) (ε : ℝ) (he : 0 < ε) (N : ℕ)
    (low : ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∃ x ∈ S, ((S.filter (fun y => y ≠ x ∧ line[ℝ, y, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ ε * S.card)
    (S : Finset ℝ²) (hn : NonCollinearFor 5 (S : Set ℝ²)) :
    (((S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ (N + 4 * ε * S.card) * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : N ≤ S.card
    · obtain ⟨x, hx, hl⟩ := low S h hn
      have hi := ih (S.erase x) (erase_ssubset hx)
        (NonCollinearFor.subset (show (↑(S.erase x) : Set ℝ²) ⊆ ↑S from
          fun _ hy => (mem_erase.mp hy).2) hn)
      have hc : ((S.erase x).card : ℝ) + 1 = S.card := by
        exact_mod_cast card_erase_add_one hx
      have hm : ((S.erase x).card : ℝ) ≤ S.card := by linarith
      have hi' := hi.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hm
          (show (0 : ℝ) ≤ 4 * ε by positivity)) (N : ℝ)) (by positivity))
      have hb : (((S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ (((S.erase x) ×ˢ (S.erase x)).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 ((S.erase x) : Set ℝ²))).card + 4 * ((S.filter (fun y => y ≠ x ∧ line[ℝ, y, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
        exact_mod_cast hd S hn x hx
      nlinarith [congrArg (fun z : ℝ => ((N : ℝ) + 4 * ε * S.card) * z) hc]
    · have hb := card_filter_le (S ×ˢ S) (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²))
      rw [card_product] at hb
      have hb' : (((S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) ≤ (S.card : ℝ) * S.card := by exact_mod_cast hb
      apply hb'.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_le_of_nonneg (by exact_mod_cast (not_le.mp h).le) (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17_H2_R4.H2 := by
  intro hd hs c hc
  obtain ⟨N, low⟩ := hs (c / 8) (by positivity)
  obtain ⟨M, hm⟩ := exists_nat_gt (2 * (N : ℝ) / c)
  refine ⟨M, ?_⟩
  intro S hS hn
  have ht := (div_lt_iff₀ hc).mp (hm.trans_le (show (M : ℝ) ≤ S.card by exact_mod_cast hS))
  have hp : (0 : ℝ) < S.card := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.le]
  have hb := peel hd (c / 8) (by positivity) N low S hn
  have hpair : (((S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) < c * S.card * S.card := by
    exact hb.trans_lt (mul_lt_mul_of_pos_right (by linarith) hp)
  let T := (S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ line[ℝ, p.2, p.1] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ×ˢ S ×ˢ S ×ˢ S
  apply lt_of_le_of_lt (b := (T.card : ℝ))
  · apply Nat.cast_le.mpr
    apply card_le_card_of_injOn
      (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² => ((q.1, q.2.1), q.2.2))
    · intro q hq
      obtain ⟨hmq, hr⟩ := mem_filter.mp hq
      obtain ⟨hx, hyz⟩ := mem_product.mp hmq
      obtain ⟨hy, hz⟩ := mem_product.mp hyz
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
        ⟨hr.1, hr.2.2.2.2.1⟩⟩, hz⟩
    · intro p _ q _ heq
      exact congrArg (fun t : (ℝ² × ℝ²) × ℝ² × ℝ² × ℝ² =>
        (t.1.1, t.1.2, t.2)) heq
  · simp only [T, card_product, Nat.cast_mul]
    convert mul_lt_mul_of_pos_right hpair (show 0 < (S.card : ℝ) * (S.card * (S.card : ℝ)) by positivity) using 1
    <;> ring

end OMA.R_Erdos101_erdos_101_R17_H2_R4_H2_R1
