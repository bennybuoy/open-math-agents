import OMAReductions.R_Erdos420_erdos_420_parts_ii_R1

namespace OMA.R_Erdos420_erdos_420_parts_ii_R1_H2_R1
open Finset Filter
noncomputable section

private noncomputable def window (n : ℕ) : ℕ := ⌊Real.log (n : ℝ)⌋₊

private def ModulusOK (b : Finset ℕ) (X M a : ℕ) : Prop :=
  0 < M ∧ a < M ∧ Squarefree M ∧ (M : ℝ) ≤ (X : ℝ) ^ (1 / 64 : ℝ) ∧
    (∀ q ∈ M.primeFactors, (q : ℝ) ≤ Real.log X / 2) ∧
    ∀ j ∈ b, (a + j).Coprime M

private def anchors (X M a : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun u ↦ u % M = a)

private noncomputable def roughAnchors (b : Finset ℕ) (ρ : ℝ) (X M a : ℕ) : Finset ℕ := by
  classical
  exact (anchors X M a).filter (fun u ↦
    ∀ j ∈ b, ∀ p ∈ (u + j).primeFactors, (X : ℝ) ^ ρ < (p : ℝ))

private noncomputable def scale (b : Finset ℕ) (X M : ℕ) : ℝ :=
  (X : ℝ) / ((M : ℝ) * (1 + Real.log X) ^ b.card)

private noncomputable def span (k X : ℕ) : ℕ := window (4 * k * X) + 1

private noncomputable def lowCut (b : Finset ℕ) (X : ℕ) : ℕ :=
  ⌊(Real.log (Real.log (X : ℝ))) ^ (b.card + 3)⌋₊ + 1

private noncomputable def highCut (X : ℕ) : ℕ := ⌊(Real.log (X : ℝ)) ^ 2⌋₊ + 1

private noncomputable def leftWindow (k X u : ℕ) : Finset ℕ :=
  Ioc (k * u - span k X) (k * u)

private def HasCofactor (x d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ x < p ^ 2 ∧ x = d * p

private noncomputable def pairCount (b : Finset ℕ) (ρ : ℝ) (k X M a d : ℕ) : ℕ := by
  classical
  exact ∑ u ∈ roughAnchors b ρ X M a,
    ((leftWindow k X u).filter (fun x ↦ HasCofactor x d)).card

private def hit (k d u t : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ k * u = t + d * p

open scoped Classical

private def loss (b : Finset ℕ) (X : ℕ) : ℝ :=
  (1 + Real.log (highCut X)) ^ (b.card + 2) / (1 + Real.log X)

/-- Fixed shift upper sieve with a power of log log for local factors. -/
def H1 : Prop :=
  ∀ b : Finset ℕ, (∀ j ∈ b, 0 < j) → ∀ k : ℕ, 0 < k →
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ M a : ℕ, ModulusOK b X M a → ∀ d ∈ Ioc (lowCut b X) (highCut X),
    ∀ t ∈ range (span k X),
      (((roughAnchors b ρ X M a).filter (fun u ↦ hit k d u t)).card : ℝ) ≤
        scale b X M * (C * loss b X * Nat.gcd M d / d)

/-- Elementary comparison of logarithmic powers, uniform in the spacing g. -/
def H2 : Prop :=
  ∀ (b : Finset ℕ) (k : ℕ), 0 < k → ∀ C η : ℝ, 0 < C → 0 < η →
    ∀ᶠ X : ℕ in atTop, ∀ d ∈ Ioc (lowCut b X) (highCut X),
      ∀ g : ℕ, 0 < g → g ≤ d →
        ((span k X / g + 1 : ℕ) : ℝ) * (C * loss b X * g / d) ≤
          η * ((lowCut b X : ℝ) / d + 1 / (1 + Real.log (highCut X)))

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_ii_R1.H2 := by
  intro sieve compare b hb k hk ρ η hρ hη
  obtain ⟨C, hC, hs⟩ := sieve b hb k hk ρ hρ
  filter_upwards [hs, compare b k hk C η hC hη, eventually_ge_atTop 1] with X hX hc hx
  intro M a hm d hd
  change ModulusOK b X M a at hm
  change d ∈ Ioc (lowCut b X) (highCut X) at hd
  change (pairCount b ρ k X M a d : ℝ) ≤
    η * scale b X M * ((lowCut b X : ℝ) / d + 1 / (1 + Real.log (highCut X)))
  let g := Nat.gcd M d
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hd).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_right M hd0
  let A := roughAnchors b ρ X M a
  let T := (range (span k X)).filter (fun t ↦ t % g = k * a % g)
  have count : T.card ≤ span k X / g + 1 := by
    rw [← card_range (span k X / g + 1)]
    apply card_le_card_of_injOn (fun t ↦ t / g)
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp ht).1).le))
    · intro s hs' t ht he
      change s / g = t / g at he
      have e := (mem_filter.mp hs').2.trans (mem_filter.mp ht).2.symm
      have h := Nat.mod_add_div s g
      rw [he, e, Nat.mod_add_div] at h
      exact h.symm
  have bound : pairCount b ρ k X M a d ≤
      ∑ t ∈ T, (A.filter (fun u ↦ hit k d u t)).card := by
    simp only [card_filter]
    rw [sum_comm]
    unfold pairCount
    refine sum_le_sum fun u hu ↦ ?_
    rw [← card_filter]
    apply card_le_card_of_injOn (fun x ↦ k * u - x)
    · intro x hx'
      obtain ⟨hw, p, hp, _, he⟩ := mem_filter.mp hx'
      obtain ⟨hl, hr⟩ := mem_Ioc.mp hw
      have eq : k * u = k * u - x + d * p := by omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show k * u - x < span k X by omega), ?_⟩, p, hp, eq⟩
      have hu' : u % M = a := (mem_filter.mp (mem_filter.mp hu).1).2
      have eu : u % g = a % g := by
        rw [← hu', Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left M d)]
      have ed : d * p % g = 0 := Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M d) p)
      calc
        _ = (k * u - x + d * p) % g := by rw [Nat.add_mod, ed, add_zero, Nat.mod_mod]
        _ = (k * u) % g := by rw [← eq]
        _ = _ := by rw [Nat.mul_mod, eu, ← Nat.mul_mod]
    · intro x hxx y hyy he
      have hx1 := (mem_Ioc.mp (mem_filter.mp hxx).1).2
      have hy1 := (mem_Ioc.mp (mem_filter.mp hyy).1).2
      change k * u - x = k * u - y at he
      omega
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hx)
  have hscale : 0 ≤ scale b X M := by unfold scale; positivity
  have hh := Real.log_nonneg (show (1 : ℝ) ≤ highCut X by
    exact_mod_cast (show 1 ≤ highCut X by unfold highCut; omega))
  have hloss : 0 ≤ loss b X := by unfold loss; positivity
  apply le_trans (Nat.cast_le.mpr bound)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _t ∈ T, scale b X M * (C * loss b X * g / d) :=
      sum_le_sum fun t ht ↦ hX M a hm d hd t (mem_filter.mp ht).1
    _ ≤ ((span k X / g + 1 : ℕ) : ℝ) * (scale b X M * (C * loss b X * g / d)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm, mul_comm η, mul_assoc (scale b X M) η]
      exact mul_le_mul_of_nonneg_left (hc d hd g hg (Nat.gcd_le_right M hd0)) hscale

end
end OMA.R_Erdos420_erdos_420_parts_ii_R1_H2_R1
