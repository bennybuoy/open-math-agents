import OMAReductions.R_Erdos782_erdos_782_parts_i_R1

namespace OMA.R_Erdos782_erdos_782_parts_i_R1_H2_R1

/-- Finite integer interval Helly principle, by taking the largest of the
least feasible points. -/
def H1 : Prop :=
  ∀ (k : ℕ) (P : Fin k → ℕ → Prop),
    (∀ (i : Fin k) (x y z : ℕ), x ≤ y → y ≤ z → P i x → P i z → P i y) →
    (∀ i j : Fin k, ∃ x : ℕ, P i x ∧ P j x) →
    ∃ x : ℕ, ∀ i : Fin k, P i x

/-- Find offsets from zero with positive increments a. For every two indices
the corresponding affine errors relative to the first increment can be
made small at a pair-dependent natural number. Each test involves only
two linear strips in one variable. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, 2 ≤ k →
    ∃ p a : ℕ → ℕ, p 0 = 0 ∧ (∀ i : ℕ, 0 < a i) ∧
      (∀ i : ℕ, p (i+1) = p i + a i) ∧
      ∀ i j : Fin k, ∃ x : ℕ, ∀ t : Fin k, t = i ∨ t = j →
        let u := a t * (2*x + 2*p t + a t)
        let v := a 0 * (2*x + a 0)
        u ≤ v + B ∧ v ≤ u + B

theorem main : H1 → H2 → OMA.R_Erdos782_erdos_782_parts_i_R1.H2 := by
  rintro helly ⟨B, hB⟩
  refine ⟨2*B+1, by omega, ?_⟩
  intro k hk
  obtain ⟨p, a, _, ha, hp, pairs⟩ := hB k hk
  let g : ℕ → ℕ → ℕ := fun i x => a i * (2*x + 2*p i + a i)
  let v : ℕ → ℕ := fun x => a 0 * (2*x + a 0)
  let P : Fin k → ℕ → Prop := fun i x => g i x ≤ v x + B ∧ v x ≤ g i x + B
  have convex : ∀ (i : Fin k) (x y z : ℕ), x ≤ y → y ≤ z → P i x → P i z → P i y := by
    intro i x y z hxy hyz hx hz
    unfold P g v at *
    have cross (a₁ a₂ b₁ b₂ : ℕ) (h : a₁ ≤ a₂) (h' : b₁ ≤ b₂) :
        a₁*b₂ + a₂*b₁ ≤ a₁*b₁ + a₂*b₂ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [Nat.mul_le_mul_left d h']
    rcases le_total (a i) (a 0) with h | h
    · constructor
      · nlinarith only [hx.1, cross _ _ _ _ h hxy]
      · nlinarith only [hz.2, cross _ _ _ _ h hyz]
    · constructor
      · nlinarith only [hz.1, cross _ _ _ _ h hyz]
      · nlinarith only [hx.2, cross _ _ _ _ h hxy]
  obtain ⟨x, hx⟩ := helly k P convex (by
    intro i j
    obtain ⟨w, hw⟩ := pairs i j
    exact ⟨w, hw i (.inl rfl), hw j (.inr rfl)⟩)
  have mono : StrictMono p := strictMono_nat_of_lt_succ (by
    intro i
    rw [hp]
    exact Nat.lt_add_of_pos_right (ha i))
  refine ⟨fun i => x + p i, fun i j hij => Nat.add_lt_add_left (mono hij) x, ?_⟩
  intro i j hi hj
  have gap (t : ℕ) :
      (x + p (t+1) - (x + p t)) * (x + p (t+1) + (x + p t)) = g t x := by
    rw [hp, ← Nat.add_assoc, Nat.add_sub_cancel_left]
    unfold g
    ring
  dsimp
  rw [gap, gap]
  have h₁ : g i x ≤ v x + B := (hx ⟨i, by omega⟩).1
  have h₂ : v x ≤ g j x + B := (hx ⟨j, by omega⟩).2
  omega

end OMA.R_Erdos782_erdos_782_parts_i_R1_H2_R1
