import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2

namespace OMA.R_Erdos782_erdos_782_parts_ii_R2_H2_R2

-- Integrate vanishing mixed differences on the Boolean lattice.
def H1 : Prop :=
  ∀ (d : ℕ) (f : Finset (Fin d) → ℚ),
    (∀ (s : Finset (Fin d)) (i j : Fin d), i ∉ s → j ∉ s → i ≠ j →
      f (insert i (insert j s)) + f s = f (insert i s) + f (insert j s)) →
    ∀ s : Finset (Fin d), f s = f ∅ + ∑ i ∈ s, (f {i} - f ∅)

-- Only the face omitting p needs labels. The Laurent expression encodes
-- both ends of each p-edge, with common square difference 4*c.
def H2 : Prop :=
  ∀ (d : ℕ) (p : Fin d), ∃ (c : ℚ) (t : Finset (Fin d) → ℚ),
    c ≠ 0 ∧ (∀ s, p ∉ s → t s ≠ 0) ∧
    let F := fun s => t s ^ 2 + (c / t s) ^ 2
    (∀ i, i ≠ p → F {i} ≠ F ∅) ∧
    ∀ (s : Finset (Fin d)) (i j : Fin d), p ∉ s → i ≠ p → j ≠ p →
      i ∉ s → j ∉ s → i ≠ j →
      F (insert i (insert j s)) + F s = F (insert i s) + F (insert j s)

theorem main : H1 → H2 → OMA.R_Erdos782_erdos_782_parts_ii_R2.H2 := by
  intro integrate labels d
  by_cases hd : Nonempty (Fin d)
  · obtain ⟨p⟩ := hd
    obtain ⟨c, t, hc, ht, hsep, hface⟩ := labels d p
    let F := fun s => t s ^ 2 + (c / t s) ^ 2
    let f := fun s : Finset (Fin d) => F (s.erase p)
    have affine := integrate d f (by
      intro s i j hi hj hij
      by_cases hip : i = p
      · subst i
        simp [f, add_comm]
      by_cases hjp : j = p
      · subst j
        simp [f, Finset.erase_insert_of_ne hip]
      simpa [f, F, Finset.erase_insert_of_ne hip, Finset.erase_insert_of_ne hjp] using
        hface (s.erase p) i j (Finset.notMem_erase _ _) hip hjp
          (fun h => hi (Finset.mem_of_mem_erase h))
          (fun h => hj (Finset.mem_of_mem_erase h)) hij)
    refine ⟨f ∅ - 2*c, fun i => (f {i} - f ∅) + (if p = i then 4*c else 0), ?_, ?_⟩
    · intro i
      by_cases h : p = i
      · subst i
        simp [f, hc]
      · simp only [if_neg h, add_zero]
        apply sub_ne_zero.mpr
        unfold f
        rw [Finset.erase_eq_of_notMem (show p ∉ ({i} : Finset (Fin d)) by simpa using h), Finset.erase_empty]
        exact hsep i (Ne.symm h)
    · intro s
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← sub_eq_of_eq_add' (affine s)]
      have hn := ht (s.erase p) (Finset.notMem_erase _ _)
      by_cases h : p ∈ s
      · refine ⟨t (s.erase p) + c / t (s.erase p), ?_⟩
        rw [if_pos h]
        unfold f F
        field_simp
        <;> ring
      · refine ⟨t (s.erase p) - c / t (s.erase p), ?_⟩
        rw [if_neg h]
        unfold f F
        field_simp
        <;> ring
  · haveI : IsEmpty (Fin d) := not_nonempty_iff.mp hd
    exact ⟨0, fun _ => 0, fun i => isEmptyElim i, fun s => ⟨0, by simp⟩⟩

end OMA.R_Erdos782_erdos_782_parts_ii_R2_H2_R2
