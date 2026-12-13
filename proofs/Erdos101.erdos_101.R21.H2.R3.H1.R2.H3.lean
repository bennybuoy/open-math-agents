import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3_H1_R2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R2.H3 := by
  constructor
  · have h : linesWithPointsFor 4 (↑(∅ : Finset ℝ²) : Set ℝ²) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro L ⟨⟨p, hp, _⟩, _⟩
      exact Finset.notMem_empty p hp
    rw [h, Set.ncard_empty, Nat.cast_zero]
  intro S x _ cap
  refine ⟨NonCollinearFor.subset (fun _ hy => (Finset.mem_erase.mp hy).2) cap, ?_⟩
  have fin (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
    apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let A := linesWithPointsFor 4 (↑(S.erase x) : Set ℝ²)
  let B := {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | x ∈ L}
  have cover : linesWithPointsFor 4 (S : Set ℝ²) ⊆ A ∪ B := by
    intro L hL
    by_cases hx : x ∈ L
    · exact Or.inr ⟨hL, hx⟩
    left
    have keep (y : ℝ²) (hy : y ∈ L) (hs : y ∈ S) : y ∈ S.erase x :=
      Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy), hs⟩
    obtain ⟨⟨p, hp, q, hq, hpq, he⟩, hc⟩ := hL
    refine ⟨⟨p, keep p (he ▸ left_mem_affineSpan_pair ℝ p q) hp,
      q, keep q (he ▸ right_mem_affineSpan_pair ℝ p q) hq, hpq, he⟩, ?_⟩
    have eq : (L : Set ℝ²) ∩ ↑(S.erase x) = (L : Set ℝ²) ∩ ↑S := by
      ext y
      exact ⟨fun h => ⟨h.1, (Finset.mem_erase.mp h.2).2⟩, fun h => ⟨h.1, keep y h.1 h.2⟩⟩
    rw [eq]
    exact hc
  have hf : (A ∪ B).Finite := (fin (S.erase x)).union ((fin S).sep _)
  exact_mod_cast (Set.ncard_le_ncard cover hf).trans (Set.ncard_union_le A B)
