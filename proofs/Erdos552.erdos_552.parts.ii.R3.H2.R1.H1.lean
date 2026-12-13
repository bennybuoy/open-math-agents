import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1.H1 := by
  intro N n G inst h
  calc
    N * (N - n) = ∑ _ : Fin N, (N - n) := by simp
    _ ≤ ∑ v, G.degree v := by
      apply Finset.sum_le_sum
      intro v _
      have bound : Gᶜ.degree v < n := by
        by_contra! hn
        obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq
          (s := Gᶜ.neighborFinset v) hn
        apply h
        refine completeBipartiteGraph_isContained_iff.mpr
          ⟨{v}, s, by simp, by simpa using hc, ?_⟩
        intro x hx y hy
        have e : x = v := by simpa using hx
        subst x
        exact (Gᶜ.mem_neighborFinset v y).mp (hs hy)
      rw [degree_compl, Fintype.card_fin] at bound
      omega
