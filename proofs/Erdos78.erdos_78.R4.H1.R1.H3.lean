import OMAReductions.R_Erdos78_erdos_78_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R4_H1_R1.H3 := by
  intro n k S h
  let e := S.orderEmbOfFin rfl
  let a : Fin k ↪ Fin S.card :=
    ⟨fun i => ⟨i.val, by omega⟩, by
      intro i j hij
      exact Fin.ext (congrArg (@Fin.val S.card) hij)⟩
  let b : Fin k ↪ Fin S.card :=
    ⟨fun i => ⟨k + i.val, by omega⟩, by
      intro i j hij
      exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val S.card) hij))⟩
  refine ⟨Finset.univ.map (a.trans e.toEmbedding), Finset.univ.map (b.trans e.toEmbedding),
    ?_, ?_, by simp, by simp, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfFin_mem rfl (a i)
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact S.orderEmbOfFin_mem rfl (b j)
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    apply e.strictMono (show a i < b j from ?_)
    change i.val < k + j.val
    omega
