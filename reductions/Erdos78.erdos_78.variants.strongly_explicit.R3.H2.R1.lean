import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R3

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R3_H2_R1

open ComplexityTheory

/-- Polynomial-time preprocessing of a binary query by computing the scale
and putting the two vertex labels in increasing order. -/
def H1 : Prop :=
  ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f →
    IsPolyTime (fun p : ℕ × ℕ × ℕ =>
      f (Nat.log 2 p.1, min p.2.1 p.2.2, max p.2.1 p.2.2))

/-- A two-source disperser on (d+1)-bit strings. Each source ranges over
C*d distinct labels. The two lists need no ordering or mutual disjointness. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∃ D : ℕ, ∀ d ≥ D, ∀ x y : Fin (C * d) → ℕ,
      Function.Injective x → Function.Injective y →
      (∀ i, x i < 2 ^ (d + 1)) → (∀ j, y j < 2 ^ (d + 1)) →
      ∀ b : Bool, ∃ i j, f (d, x i, y j) = b

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R3.H2 := by
  rintro hpre ⟨C, hC, f, hf, D, hrect⟩
  let adj := fun p : ℕ × ℕ × ℕ =>
    f (Nat.log 2 p.1, min p.2.1 p.2.2, max p.2.1 p.2.2)
  refine ⟨2 * C, by omega, adj, hpre f hf, 2 ^ D, ?_⟩
  intro n hn S hS
  let d := Nat.log 2 n
  have hd : D ≤ d := Nat.le_log_of_pow_le (by decide) hn
  have hn' : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) n
  let m := C * d
  have hs : S.card = m + m := by rw [hS, mul_assoc, two_mul]
  let e := S.orderEmbOfFin hs
  let l : Fin m → Fin (m + m) := fun i => ⟨i.val, by omega⟩
  let r : Fin m → Fin (m + m) := fun i => ⟨m + i.val, by omega⟩
  have hl : Function.Injective (fun i => (e (l i)).val) := by
    intro i j hij
    have h : i.val = j.val := congrArg (fun k : Fin (m + m) => k.val) (e.injective (Fin.ext hij))
    exact Fin.ext h
  have hr : Function.Injective (fun i => (e (r i)).val) := by
    intro i j hij
    have h : m + i.val = m + j.val := congrArg (fun k : Fin (m + m) => k.val) (e.injective (Fin.ext hij))
    exact Fin.ext (Nat.add_left_cancel h)
  have both (b : Bool) : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      adj (n, u.val, v.val) = b ∧ adj (n, v.val, u.val) = b := by
    obtain ⟨i, j, hij⟩ := hrect d hd _ _ hl hr
      (fun i => lt_trans (e (l i)).isLt hn') (fun j => lt_trans (e (r j)).isLt hn') b
    have hlt : e (l i) < e (r j) := e.strictMono (show i.val < m + j.val by omega)
    refine ⟨e (l i), S.orderEmbOfFin_mem hs _, e (r j), S.orderEmbOfFin_mem hs _,
      hlt.ne, ?_⟩
    have hle : (e (l i)).val ≤ (e (r j)).val := hlt.le
    simp only [adj, min_eq_left hle, max_eq_right hle, min_eq_right hle, max_eq_left hle]
    exact ⟨hij, hij⟩
  obtain ⟨u, hu, v, hv, hne, ht, _⟩ := both true
  exact ⟨both false, u, hu, v, hv, hne, Or.inl ht⟩

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R3_H2_R1
