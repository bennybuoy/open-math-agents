import OMAReductions.R_Erdos422_erdos_422_R1

namespace OMA.R_Erdos422_erdos_422_R1_H2_R1

/-- A barrier lemma for additive recurrences. Strong induction propagates the
block bound because at least one summand comes from inside the protected tail. -/
def H1 : Prop :=
  ∀ (g : ℕ → ℕ) (k : ℕ),
    (∀ i : ℕ, 4 * k ≤ i → i ≤ 16 * k → k < g i) →
    (∀ n : ℕ, 16 * k < n → ∃ a b : ℕ, (4 * k ≤ a ∧ a < n ∨ 4 * k ≤ b ∧ b < n) ∧
      g n = g a + g b) →
    ∀ i : ℕ, 4 * k ≤ i → k < g i

/-- Eventually two consecutive terms cannot both exceed three quarters
of the next index. This allows isolated large spikes. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ B : ℕ, ∀ n : ℕ, B < n →
      4 * g (n - 1) ≤ 3 * n ∨ 4 * g (n - 2) ≤ 3 * n

/-- At suitable scales the first 4k terms cover at most k-D of the
positive values through k, and the following block stays above k.
Both tests at a given scale inspect only the first 16k terms. -/
def H3 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∀ D : ℕ, ∃ k : ℕ,
      (Finset.Icc 1 k ∩ (Finset.Icc 1 (4 * k)).image g).card + D ≤ k ∧
      ∀ i : ℕ, 4 * k ≤ i → i ≤ 16 * k → k < g i

theorem main : H1 → H2 → H3 → OMA.R_Erdos422_erdos_422_R1.H2 := by
  intro barrier spikes deficit g h0 h1 h2 pos recQ N
  obtain ⟨B, hB⟩ := spikes g h0 h1 h2 pos recQ
  obtain ⟨k, count, block⟩ := deficit g h0 h1 h2 pos recQ (N + B + 1)
  have tail : ∀ i : ℕ, 4 * k ≤ i → k < g i := by
    apply barrier g k block
    intro n hn
    have p := pos (n - 1) (by omega)
    have q := pos (n - 2) (by omega)
    refine ⟨n - g (n - 1), n - g (n - 2), ?_, (recQ n (by omega)).2.2⟩
    rcases hB n (by omega) with h | h <;> omega
  by_contra! hall
  have sub : Finset.Ioc N k ⊆ Finset.Icc 1 k ∩ (Finset.Icc 1 (4 * k)).image g := by
    intro m hm
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨x, hx, eq⟩ := hall m lo
    have small : x ≤ 4 * k := by
      by_contra! big
      have := tail x (by omega)
      omega
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩,
      Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx, small⟩, eq⟩⟩
  have bound := Finset.card_le_card sub
  rw [Nat.card_Ioc] at bound
  omega

end OMA.R_Erdos422_erdos_422_R1_H2_R1
