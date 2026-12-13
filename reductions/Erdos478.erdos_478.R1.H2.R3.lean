import OMAReductions.R_Erdos478_erdos_478_R1

/-!
The j-th binomial moment counts unordered sets of j distinct indices
with a common factorial residue, divided by p. H2 asks for fixed-order
collision asymptotics. This is a sufficient condition and may be stronger
than the original conjecture. No uniformity in j is required.
-/

namespace OMA.R_Erdos478_erdos_478_R1_H2_R3

open scoped Classical

/-- Finite Bonferroni bounds for an arbitrary map into ZMod p. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p) (m : ℕ),
    let a := fun j : ℕ =>
      (∑ r : ZMod p, (((Finset.Ico 1 p).filter (fun k => f k = r)).card.choose j : ℝ)) / p
    let d := (((Finset.univ : Finset (ZMod p)).filter
      (fun r => ∀ k ∈ Finset.Ico 1 p, f k ≠ r)).card : ℝ) / p
    (∑ j ∈ Finset.range (2*m), (-1 : ℝ)^j * a j) ≤ d ∧ d ≤ (∑ j ∈ Finset.range (2*m+1), (-1 : ℝ)^j * a j)

/-- Fixed-order factorial collisions, with the empty selection counted once per residue. -/
def H2 : Prop :=
  ∀ (j : ℕ) (δ : ℝ), 0 < δ → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    |(∑ r : ZMod p, (((Finset.Ico 1 p).filter
    (fun k => (Nat.factorial k : ZMod p) = r)).card.choose j : ℝ)) / p - 1 / (Nat.factorial j : ℝ)| < δ

/-- Adjacent Taylor truncations of exp at -1 approximate its value. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ,
    let a := fun j : ℕ => 1 / (Nat.factorial j : ℝ)
    1 / Real.exp 1 - δ < (∑ j ∈ Finset.range (2*m), (-1 : ℝ)^j * a j) ∧
    (∑ j ∈ Finset.range (2*m+1), (-1 : ℝ)^j * a j) < 1 / Real.exp 1 + δ

theorem main : H1 → H2 → H3 → OMA.R_Erdos478_erdos_478_R1.H2 := by
  intro sieve collisions series ε hε
  let a := fun j : ℕ => 1 / (Nat.factorial j : ℝ)
  let moment := fun (p : ℕ) [Fact p.Prime] (j : ℕ) =>
    (∑ r : ZMod p, (((Finset.Ico 1 p).filter
    (fun k => (Nat.factorial k : ZMod p) = r)).card.choose j : ℝ)) / p
  let partialSum := fun (b : ℕ → ℝ) (n : ℕ) =>
    ∑ j ∈ Finset.range n, (-1 : ℝ)^j * b j
  have approx (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
      ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
        |partialSum (moment p) n - partialSum a n| < δ := by
    induction n generalizing δ with
    | zero =>
      refine ⟨0, ?_⟩
      intro p hp _
      simpa [partialSum] using hd
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih (δ/2) (half_pos hd)
      obtain ⟨Q, hQ⟩ := collisions n (δ/2) (half_pos hd)
      refine ⟨max P Q, ?_⟩
      intro p hp h
      have x := hP p (le_of_max_le_left h)
      have y : |moment p n - a n| < δ/2 := hQ p (le_of_max_le_right h)
      rw [show partialSum (moment p) (n+1) - partialSum a (n+1) =
          (partialSum (moment p) n - partialSum a n) +
          (-1 : ℝ)^n * (moment p n - a n) by
            simp only [partialSum, Finset.sum_range_succ]
            ring]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith
  obtain ⟨m, hl, hu⟩ := series (ε/2) (half_pos hε)
  obtain ⟨P, hP⟩ := approx (2*m) (ε/2) (half_pos hε)
  obtain ⟨Q, hQ⟩ := approx (2*m+1) (ε/2) (half_pos hε)
  refine ⟨max P Q, ?_⟩
  intro p hp h
  have bounds := sieve p (fun k => (Nat.factorial k : ZMod p)) m
  have x := (abs_lt.mp (hP p (le_of_max_le_left h))).1
  have y := (abs_lt.mp (hQ p (le_of_max_le_right h))).2
  have combine (d c l u b t : ℝ) (h₁ : l ≤ d) (h₂ : d ≤ u)
      (h₃ : -(ε/2) < l - b) (h₄ : u - t < ε/2)
      (h₅ : c - ε/2 < b) (h₆ : t < c + ε/2) : |d - c| < ε := by
    rw [abs_lt]
    constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
  exact combine _ _ (partialSum (moment p) (2*m)) (partialSum (moment p) (2*m+1))
    (partialSum a (2*m)) (partialSum a (2*m+1)) bounds.1 bounds.2 x y hl hu

end OMA.R_Erdos478_erdos_478_R1_H2_R3
