import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1

/-! Count pivot-adjacent chambers by their strict sign patterns away from the pivot. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Interpolate strict separators on opposite sides of a pivot while retaining all
other signs. The resulting separator passes through the pivot. -/
def H1 : Prop :=
  ∀ (T U : Finset ℝ²) (p : ℝ²), p ∈ T →
    let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
    let side := fun (U : Finset ℝ²) (p : ℝ²) =>
      (if p ∈ U then U.erase p else insert p U) ∈ C
    U ∈ C → side U p →
    let S := T.erase p
    let patterns := S.powerset.filter (fun V => ∃ a b : ℝ,
      (∀ q ∈ S, a * (q 0 - p 0) + b * (q 1 - p 1) ≠ 0) ∧
      V = S.filter (fun q => 0 < a * (q 0 - p 0) + b * (q 1 - p 1)))
    U.erase p ∈ patterns

/-- The distinct unoriented lines through the pivot give two boundary rays each
in the normal plane. Strict signs are constant between successive rays. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∉ S → S.Nonempty →
    let patterns := S.powerset.filter (fun V => ∃ a b : ℝ,
      (∀ q ∈ S, a * (q 0 - p 0) + b * (q 1 - p 1) ≠ 0) ∧
      V = S.filter (fun q => 0 < a * (q 0 - p 0) + b * (q 1 - p 1)))
    patterns.card ≤ 2 * (S.image (fun q => affineSpan ℝ {p, q})).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1.H2 := by
  classical
  intro interpolate sectors T hT _
  dsimp only
  intro p hp
  let C := T.powerset.filter (fun U => ∃ a b c : ℝ,
      (∀ p ∈ T, a * p 0 + b * p 1 + c ≠ 0) ∧
      U = T.filter (fun p => 0 < a * p 0 + b * p 1 + c))
  let side := fun (U : Finset ℝ²) (p : ℝ²) =>
      (if p ∈ U then U.erase p else insert p U) ∈ C
  let S := T.erase p
  let patterns := S.powerset.filter (fun V => ∃ a b : ℝ,
      (∀ q ∈ S, a * (q 0 - p 0) + b * (q 1 - p 1) ≠ 0) ∧
      V = S.filter (fun q => 0 < a * (q 0 - p 0) + b * (q 1 - p 1)))
  let D := C.filter (fun U => side U p)
  change D.card ≤ 4 * (S.image (fun q => affineSpan ℝ {p, q})).card
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [S]
    rw [Finset.card_erase_of_mem hp]
    omega
  have bound : patterns.card ≤ 2 * (S.image (fun q => affineSpan ℝ {p, q})).card :=
    sectors S p (Finset.notMem_erase p T) hS
  have maps (U : Finset ℝ²) (hU : U ∈ D) : U.erase p ∈ patterns := by
    obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hU
    exact interpolate T U p hp hc hs
  let encode (U : Finset ℝ²) := (U.erase p, decide (p ∈ U))
  have count : D.card ≤ (patterns ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn encode
    · intro U hU
      exact Finset.mem_product.mpr ⟨maps U hU, Finset.mem_univ _⟩
    · intro U _ V _ he
      have h₁ : U.erase p = V.erase p := congrArg Prod.fst he
      have h₂ : decide (p ∈ U) = decide (p ∈ V) := congrArg Prod.snd he
      ext q
      by_cases hq : q = p
      · subst q
        simpa using h₂
      · simpa [hq] using (Finset.ext_iff.mp h₁ q)
  simp at count
  omega

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1_H2_R1
