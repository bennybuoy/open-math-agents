import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical

/-- A generic segment between chamber interiors crosses one separating
plane first, giving a single flip toward the second sign pattern. -/
def H1 : Prop :=
  ∀ T : Finset ℝ²,
    let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
    ∀ U ∈ C, ∀ V ∈ C, U ≠ V → ∃ p ∈ T,
      ¬ (p ∈ U ↔ p ∈ V) ∧ (if p ∈ U then U.erase p else insert p U) ∈ C

/-- Prescribing at most two signs never determines the entire chamber.
An affine function vanishing on the prescribed points can vary at an
off-line point, and a generic perturbation removes any remaining zeros. -/
def H2 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
    ∀ U ∈ C, ∀ S ⊆ T, S.card ≤ 2 →
      ∃ V ∈ C, U ≠ V ∧ ∀ p ∈ S, (p ∈ U ↔ p ∈ V)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1.H1 := by
  classical
  intro cross vary T hT hn
  dsimp only
  intro U hU
  let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
    (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
    U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
  let S := T.filter fun p => (if p ∈ U then U.erase p else insert p U) ∈ C
  change 3 ≤ S.card
  by_contra! h
  obtain ⟨V, hV, hne, agree⟩ := vary T hT hn U hU S (Finset.filter_subset _ _) (by omega)
  obtain ⟨p, hp, differ, flip⟩ := cross T U hU V hV hne
  exact differ (agree p (Finset.mem_filter.mpr ⟨hp, flip⟩))

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1_H1_R1
