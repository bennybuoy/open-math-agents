import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2

namespace OMA.R_Erdos654_erdos_654_variants_general_position_R2_H2_R1

open Filter Finset EuclideanGeometry

/-- A discrete second moment inequality, sharp for fibers of sizes two and three. -/
def H1 : Prop :=
  ∀ (s : Finset ℝ²) (f : ℝ² → ℝ),
    5 * #s ≤ 6 * #(s.image f) + ∑ r ∈ s.image f, (#{y ∈ s | f y = r}) ^ 2

/-- A uniform saving from three in the normalized global count of ordered
equal-distance triples (x,y,z), allowing y = z but excluding the apex. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    (∑ x ∈ A, (k * (∑ r ∈ (A.erase x).image (fun y => dist y x),
      (#{y ∈ A.erase x | dist y x = r}) ^ 2) + n)) < n * (3 * k * n)

lemma second_moment : H1 := by
  intro s f
  have pointwise (t : ℕ) : 5 * t ≤ 6 + t ^ 2 := by
    by_cases h : t ≤ 2
    · interval_cases t <;> decide
    · have ht : 3 ≤ t := by omega
      nlinarith
  have h := Finset.sum_le_sum (s := s.image f)
    (fun r _ => pointwise (#{y ∈ s | f y = r}))
  rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_image f s,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 6] at h
  exact h

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_variants_general_position_R2.H2 := by
  intro moment energy
  obtain ⟨k, hk, he⟩ := energy
  refine ⟨12 * k, by omega, ?_⟩
  filter_upwards [he, eventually_ge_atTop (10 * k)] with n hn hlarge
  intro A hA hgp
  let E := fun x : ℝ² => ∑ r ∈ (A.erase x).image (fun y => dist y x),
    (#{y ∈ A.erase x | dist y x = r}) ^ 2
  have small : ∃ x ∈ A, k * E x + n < 3 * k * n := by
    by_contra! hall
    apply (Nat.not_le_of_lt (hn A hA hgp))
    calc
      n * (3 * k * n) = ∑ _x ∈ A, 3 * k * n := by
        rw [Finset.sum_const, smul_eq_mul, hA]
      _ ≤ _ := Finset.sum_le_sum hall
  obtain ⟨x, hx, hsmall⟩ := small
  refine ⟨x, hx, ?_⟩
  have hm := moment (A.erase x) (fun y => dist y x)
  have hd : #((A.erase x).image (fun y => dist y x)) = distinctDistancesFrom A x := by
    unfold distinctDistancesFrom
    congr 1
    ext r
    simp
  rw [hd] at hm
  change 5 * #(A.erase x) ≤ 6 * distinctDistancesFrom A x + E x at hm
  have hs : #(A.erase x) + 1 = n := by rw [card_erase_add_one hx, hA]
  have hb : 5 * n ≤ 6 * distinctDistancesFrom A x + E x + 5 := by omega
  linarith only [Nat.mul_le_mul_left k hb, hsmall, hlarge]

end OMA.R_Erdos654_erdos_654_variants_general_position_R2_H2_R1
