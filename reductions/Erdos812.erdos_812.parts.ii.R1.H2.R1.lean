import OMAReductions.R_Erdos812_erdos_812_parts_ii_R1

namespace OMA.R_Erdos812_erdos_812_parts_ii_R1_H2_R1

/-- Ordinary finite Ramsey theorem. -/
def H1 : Prop := ∀ n : ℕ, ∃ m : ℕ, ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))

/-- Five-step growth. Adjoin a disjoint K₆-free graph on n² vertices
with independence number below n to an extremal graph for R n.
The auxiliary graph is accessible by the first moment method with p = n^(-9/10). -/
def H2 : Prop :=
  let R : ℕ → ℕ := fun n => sInf {m : ℕ | ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))}
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R n + n^2 ≤ R (n+5)

/-- Local regularity only after a small increment. No restriction is placed
on the ratio following an increment of at least n². -/
def H3 : Prop :=
  let R : ℕ → ℕ := fun n => sInf {m : ℕ | ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))}
  let gap : ℕ → ℕ := fun n => R (n+1) - R n
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
  gap n < n^2 → gap (n+1) ≤ C * gap n

lemma propagate (gap : ℕ → ℕ) (C N n : ℕ) (hc : 1 ≤ C) (hn : N ≤ n)
    (h : ∀ i : ℕ, N ≤ i → gap i < i^2 → gap (i+1) ≤ C * gap i)
    (small : 5 * C^5 * gap n < n^2) (j : ℕ) (hj : j ≤ 5) :
    gap (n+j) ≤ C^j * gap n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega)
    have bound : C^j * gap n ≤ 5 * C^5 * gap n := by
      apply Nat.mul_le_mul_right
      have hp : C^j ≤ C^5 := Nat.pow_le_pow_right hc (by omega)
      omega
    have sq : n^2 ≤ (n+j)^2 := Nat.pow_le_pow_left (by omega) _
    calc
      gap (n+j+1) ≤ C * gap (n+j) := h _ (by omega) (by omega)
      _ ≤ C * (C^j * gap n) := Nat.mul_le_mul_left _ prev
      _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos812_erdos_812_parts_ii_R1.H2 := by
  let R : ℕ → ℕ := fun n => sInf {m : ℕ | ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))}
  let gap : ℕ → ℕ := fun n => R (n+1) - R n
  rintro fin ⟨A, ha⟩ ⟨C, B, hc, hb⟩
  refine ⟨5 * C^5, max A B + 1, by have : 0 < C := hc; exact Nat.succ_le_of_lt (by positivity), ?_⟩
  intro n hn
  have lower : n^2 ≤ 5 * C^5 * gap n := by
    by_contra! small
    have total : ∀ j : ℕ, j ≤ 5 → R (n+j) ≤ R n + j * (C^5 * gap n) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have step : gap (n+j) ≤ C^5 * gap n :=
          (propagate gap C B n hc (by omega) hb small j (by omega)).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc (by omega)))
        change R (n+j+1) - R (n+j) ≤ C^5 * gap n at step
        rw [← Nat.add_assoc]
        have prev := ih (by omega)
        rw [Nat.succ_mul]
        omega
    have large := ha n (by omega)
    change R n + n^2 ≤ R (n+5) at large
    have upper := total 5 le_rfl
    rw [Nat.mul_assoc] at small
    omega
  refine ⟨R n, Nat.sInf_mem (show {m : ℕ | ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))}.Nonempty from fin n), ?_⟩
  intro M hM
  have lt : M < R (n+1) := by
    by_contra! ge
    have le : gap n + R n ≤ M := by
      unfold gap
      have hnpos : 0 < n := by omega
      have hg : 0 < gap n := by
        by_contra! h
        have hz : gap n = 0 := by omega
        rw [hz, Nat.mul_zero] at lower
        exact (Nat.not_lt_of_ge lower) (by positivity)
      unfold gap at hg
      omega
    have := Nat.mul_le_mul_left (5 * C^5) le
    rw [Nat.mul_add] at this
    omega
  have fail : ¬ (∀ G : SimpleGraph (Fin M), ∃ S : Finset (Fin M), S.card = n+1 ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) := by
    intro hf
    apply Nat.not_le_of_lt lt
    apply Nat.sInf_le
    exact hf
  push Not at fail
  exact fail

end OMA.R_Erdos812_erdos_812_parts_ii_R1_H2_R1
