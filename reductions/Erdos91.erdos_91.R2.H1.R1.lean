import OMAReductions.R_Erdos91_erdos_91_R2

namespace OMA.R_Erdos91_erdos_91_R2_H1_R1

open EuclideanGeometry Erdos91
open scoped Classical

/-- A coarse grid bound, with attainment. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ S : Finset ℝ²,
    IsOptimal S m ∧ 3 * distinctDistances S < m

/-- Rigidity of the deletion family. If all deletions retain the full distance
spectrum and are mutually similar, the parent must have many distances.
One route is to use the common diameter to force scale one, then compare
sums of squared distances to put all points on a circle. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², 4 ≤ S.card →
    (∀ x ∈ S, distanceSet (S.erase x) = distanceSet S) →
    (∀ x ∈ S, ∀ y ∈ S, DilationEquivSimilar (S.erase x) (S.erase y)) →
    S.card ≤ 3 * distinctDistances S

/-- Only the right endpoints of plateaus require a separate construction. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1) →
    ∃ A B : Finset ℝ², IsOptimal A n ∧ IsOptimal B n ∧ ¬ DilationEquivSimilar A B

theorem main : H1 → H2 → H3 → OMA.R_Erdos91_erdos_91_R2.H1 := by
  classical
  rintro ⟨M, grid⟩ rigid ⟨K, jump⟩
  let N := max 4 (max M K)
  have pairs : ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
      IsOptimal A n ∧ IsOptimal B n ∧ ¬ DilationEquivSimilar A B := by
    intro n hn
    dsimp [N] at hn
    by_cases h : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1)
    · exact jump n (by omega) h
    obtain ⟨S, ⟨hc, hd⟩, small⟩ := grid (n + 1) (by omega)
    have del : ∀ x ∈ S, IsOptimal (S.erase x) n ∧
        distanceSet (S.erase x) = distanceSet S := by
      intro x hx
      have c : (S.erase x).card = n := by rw [Finset.card_erase_of_mem hx, hc]; omega
      have sub : distanceSet (S.erase x) ⊆ distanceSet S := by
        apply Finset.image_mono
        intro p hp
        obtain ⟨ha, hb, ne⟩ := Finset.mem_offDiag.mp hp
        exact Finset.mem_offDiag.mpr
          ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, ne⟩
      have lo : minimalDistinctDistances ℝ² n ≤ distinctDistances (S.erase x) :=
        Nat.sInf_le ⟨S.erase x, c, rfl⟩
      have hi : distinctDistances (S.erase x) ≤ distinctDistances S :=
        Finset.card_le_card sub
      have eq : distinctDistances S ≤ distinctDistances (S.erase x) := by omega
      exact ⟨⟨c, by omega⟩, Finset.eq_of_subset_of_card_le sub eq⟩
    by_contra none
    apply (not_le_of_gt small)
    rw [← hc]
    apply rigid S (by omega) (fun x hx => (del x hx).2)
    intro x hx y hy
    by_contra ne
    exact none ⟨_, _, (del x hx).1, (del y hy).1, ne⟩
  choose A B good using pairs
  let P : Finset ℝ² → Prop := fun X => ∃ n : ℕ, ∃ hn : N ≤ n,
    DilationEquivSimilar (A n hn) X
  have transport : ∀ X Y : Finset ℝ², DilationEquivSimilar X Y → P X → P Y := by
    rintro X Y ⟨f, hf⟩ ⟨n, hn, g, hg⟩
    refine ⟨n, hn, g.trans f, ?_⟩
    change (f ∘ g) '' (↑(A n hn) : Set ℝ²) = ↑Y
    rw [Set.image_comp, hg, hf]
  refine ⟨P, ?_, N, ?_⟩
  · rintro X Y ⟨f, hf⟩
    refine ⟨transport X Y ⟨f, hf⟩, transport Y X ⟨f.symm, ?_⟩⟩
    rw [← hf, Set.image_image]
    simp
  · intro n hn
    obtain ⟨ha, hb, ne⟩ := good n hn
    refine ⟨_, _, ha, hb, ⟨n, hn, DilationEquiv.refl ℝ², Set.image_id _⟩, ?_⟩
    rintro ⟨m, hm, f, hf⟩
    have card := congrArg Set.ncard hf
    rw [Set.ncard_image_of_injective _ (show Function.Injective f from f.toEquiv.injective),
      Set.ncard_coe_finset, Set.ncard_coe_finset, (good m hm).1.1, hb.1] at card
    subst m
    exact ne ⟨f, hf⟩

end OMA.R_Erdos91_erdos_91_R2_H1_R1
