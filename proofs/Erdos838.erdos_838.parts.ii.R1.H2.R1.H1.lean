import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1_H2_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R1_H2_R1.H1 := by
  classical
  intro M
  let p : ℕ → ℝ² := fun i => !₂[(i : ℝ), (i : ℝ) ^ 2]
  have inj : Function.Injective p := by
    intro i j h
    have e : (i : ℝ) = j := congrArg (fun x : ℝ² => x 0) h
    exact_mod_cast e
  refine ⟨M, le_rfl, (Finset.range (2 ^ M)).image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range]
  intro x hx y hy z hz hxy hyz hxz col
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (p i) {p j, p k})).mp col
  obtain ⟨a, ha⟩ := hv (p j) (by simp)
  obtain ⟨b, hb⟩ := hv (p k) (by simp)
  have a₀ : (j : ℝ) = a * v 0 + i := congrArg (fun x : ℝ² => x 0) ha
  have a₁ : (j : ℝ) ^ 2 = a * v 1 + (i : ℝ) ^ 2 := congrArg (fun x : ℝ² => x 1) ha
  have b₀ : (k : ℝ) = b * v 0 + i := congrArg (fun x : ℝ² => x 0) hb
  have b₁ : (k : ℝ) ^ 2 = b * v 1 + (i : ℝ) ^ 2 := congrArg (fun x : ℝ² => x 1) hb
  have det : ((j : ℝ) - i) * (k - (i : ℝ)) * (j - (k : ℝ)) = 0 := by
    calc
      _ = ((j : ℝ)^2 - (i : ℝ)^2) * (k - (i : ℝ)) -
          ((k : ℝ)^2 - (i : ℝ)^2) * (j - (i : ℝ)) := by ring
      _ = 0 := by rw [a₁, b₁, a₀, b₀]; ring
  simp only [mul_eq_zero, sub_eq_zero, Nat.cast_inj] at det
  rcases det with (e | e) | e
  · exact hxy (congrArg p e.symm)
  · exact hxz (congrArg p e.symm)
  · exact hyz (congrArg p e)
