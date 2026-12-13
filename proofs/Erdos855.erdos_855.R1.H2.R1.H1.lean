import OMAReductions.R_Erdos855_erdos_855_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos855_erdos_855_R1_H2_R1.H1 := by
  intro x y
  simp only [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
  rw [← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hp : p.Prime <;> simp [hp] <;> omega
  · rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.not_ge
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
