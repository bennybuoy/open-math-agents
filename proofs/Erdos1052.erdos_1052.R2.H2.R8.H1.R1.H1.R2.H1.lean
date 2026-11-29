import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2.H1 := by
  intro A B x p q D hA hp hpq hpx hx E hD
  have hB : 0 < B := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst B
    simp at E
    omega
  have hAB : A ≤ B := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.mul_zero] at hD
    omega
  zify [hAB] at *
  let F := (x+1 : ℤ)*(1+p)*(1+q)
  have hF : 0 < F := by dsimp [F]; positivity
  have e : (A : ℤ)*F = B*(x*p*q) := by
    dsimp [F]
    linear_combination E
  have t₁ : (p : ℤ)*(1+p)*(1+q) ≤ F := by
    dsimp [F]
    gcongr
  have t₂ : (p : ℤ)*x*(1+q) ≤ F := by
    dsimp [F]
    rw [mul_comm (p : ℤ) (x : ℤ)]
    gcongr <;> omega
  have t₃ : (p : ℤ)*x*p ≤ F := by
    dsimp [F]
    rw [mul_comm (p : ℤ) (x : ℤ)]
    gcongr <;> omega
  have gap : (p : ℤ)*(F-x*p*q) ≤ 3*F := by
    dsimp [F] at *
    linarith only [t₁, t₂, t₃]
  have scaled : (p : ℤ)*(B-A)*F ≤ 3*B*F := by
    linear_combination (B : ℤ)*gap - (p : ℤ)*e
  have deficit : (p : ℤ)*(B-A) ≤ 3*B := le_of_mul_le_mul_right scaled hF
  have bound : (p : ℤ)*B ≤ 3*D*B := by
    linear_combination (p : ℤ)*hD + (D : ℤ)*deficit
  have := le_of_mul_le_mul_right bound hB
  omega
