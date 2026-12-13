import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3_H1_R1

open Filter Real Erdos5

/-- Finite sieve objective for separated shifts. A run of consecutive primes
lies in nine translated windows and visits at least two in increasing order.
The windows allow any local logarithmic scale in the run. -/
def H1 : Prop := ∀ γ : Fin 9 → ℝ, (∀ i, 0 ≤ γ i) → StrictMono γ →
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ a b : ℕ, N ≤ a ∧ a < b ∧
    ∃ (x : ℝ) (c : ℕ → Fin 9), c a < c b ∧
      ∀ m : ℕ, a ≤ m → m ≤ b → ∀ k : ℕ, a ≤ k → k ≤ b →
        |((Nat.nth Nat.Prime m : ℝ) - x) / log k - γ (c m)| < δ

/-- A finite set disjoint from the cluster set of a real sequence
has a uniform positive distance from some tail. -/
def H2 : Prop := ∀ (u : ℕ → ℝ) (s : Set ℝ), s.Finite →
  (∀ x ∈ s, ¬ MapClusterPt x atTop u) →
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ s, ε ≤ |u n - x|

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3.H1 := by
  intro windows sep β hβ mono
  by_contra bad
  let s : Set ℝ := {x | ∃ i j : Fin 9, i < j ∧ β j - β i = x}
  have fin : s.Finite := by
    apply (Set.finite_range (fun p : Fin 9 × Fin 9 => β p.2 - β p.1)).subset
    rintro x ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  obtain ⟨ε, he, N, tail⟩ := sep normalizedGap s fin (by
    rintro x ⟨i,j,hij,rfl⟩ hx
    exact bad ⟨i,j,hij,hx⟩)
  let γ := fun i : Fin 9 => β i + i.val * (ε / 36)
  have inc : StrictMono γ := by
    intro i j hij
    exact add_lt_add_of_le_of_lt (mono hij.le)
      (mul_lt_mul_of_pos_right (by exact_mod_cast (show i.val < j.val from hij)) (by positivity))
  have close (i : Fin 9) : |γ i - β i| < ε / 4 := by
    have hi : (i.val : ℝ) < 9 := by exact_mod_cast i.isLt
    simp only [γ, add_sub_cancel_left, abs_of_nonneg (show 0 ≤ (i.val : ℝ) * (ε / 36) by positivity)]
    nlinarith
  obtain ⟨a,b,ha,hab,x,c,hc,fit⟩ := windows γ
    (fun i => add_nonneg (hβ i) (by positivity)) inc (ε / 4) (by positivity) N
  have jump : ∃ n : ℕ, a ≤ n ∧ n < b ∧ c n < c (n+1) := by
    by_contra! h
    have down (m : ℕ) (hm : a ≤ m) (mb : m ≤ b) : c m ≤ c a := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hma ih => exact (h m hma mb).trans (ih (by omega))
    exact hc.not_ge (down b hab.le le_rfl)
  obtain ⟨n,hn,nb,hj⟩ := jump
  have left := abs_lt.mp (fit n hn nb.le n hn nb.le)
  have right := abs_lt.mp (fit (n+1) (by omega) nb n hn nb.le)
  have lower := tail n (ha.trans hn) _ ⟨c n,c (n+1),hj,rfl⟩
  have ord : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n+1) :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
  rw [normalizedGap, primeGap, Nat.cast_sub ord, sub_div] at lower
  simp only [sub_div] at left right
  have e₁ := abs_lt.mp (close (c n))
  have e₂ := abs_lt.mp (close (c (n+1)))
  exact (not_lt_of_ge lower) (abs_lt.mpr ⟨by linarith, by linarith⟩)

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3_H1_R1
