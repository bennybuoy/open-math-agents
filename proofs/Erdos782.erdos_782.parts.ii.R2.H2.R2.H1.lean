import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R2_H2_R2.H1 := by
  intro d f hface
  have increment (i : Fin d) (s : Finset (Fin d)) (hi : i ∉ s) :
      f (insert i s) - f s = f {i} - f ∅ := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert j s hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      obtain ⟨hij, his⟩ := hi
      linear_combination hface s i j his hj hij + ih his
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    linear_combination increment i s hi + ih
