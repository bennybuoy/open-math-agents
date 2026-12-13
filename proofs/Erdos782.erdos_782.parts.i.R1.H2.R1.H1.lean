import OMAReductions.R_Erdos782_erdos_782_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_i_R1_H2_R1.H1 := by
  classical
  intro k P convex pairs
  cases k with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ k =>
    have feasible (i : Fin (k + 1)) : ∃ x, P i x := by
      obtain ⟨x, hx, _⟩ := pairs i i
      exact ⟨x, hx⟩
    obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => Nat.find (feasible i)) Finset.univ_nonempty
    refine ⟨Nat.find (feasible j), ?_⟩
    intro i
    obtain ⟨z, hi, hj⟩ := pairs i j
    exact convex i _ _ z (hmax i (Finset.mem_univ i))
      (Nat.find_min' (feasible j) hj) (Nat.find_spec (feasible i)) hi
