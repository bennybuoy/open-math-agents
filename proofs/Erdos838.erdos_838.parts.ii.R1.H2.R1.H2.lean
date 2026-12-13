import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1_H2_R1

open EuclideanGeometry Erdos838

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R1_H2_R1.H2 := by
  intro P n hP hn
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hn
  refine ⟨Q, hQ, Set.Triplewise.mono (Finset.coe_subset.mpr hQP) hP, ?_⟩
  unfold numConvexSubsets
  refine Set.ncard_le_ncard ?_ ?_
  · intro S hS
    exact ⟨Finset.Subset.trans hS.1 hQP, hS.2⟩
  · exact P.powerset.finite_toSet.subset (fun S hS => Finset.mem_powerset.mpr hS.1)
