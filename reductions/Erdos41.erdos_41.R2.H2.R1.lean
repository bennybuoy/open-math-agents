import OMAReductions.R_Erdos41_erdos_41_R2

/-!
Separate the real-variable oscillation criterion from a finite extremal question.
H1 follows by choosing two levels strictly between liminf and limsup.
H2 asks for a uniform bound on the number of widely separated downcrossings
in a finite B₃ sequence subject to a cubic envelope and short-pair bounds.
The length of the sequence and the gaps between crossings are unrestricted.
-/

open Filter Set

namespace OMA.R_Erdos41_erdos_41_R2_H2_R1

def H1 : Prop :=
  ∀ x : ℕ → ℝ, (∀ n : ℕ, 0 ≤ x n) →
    (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, x n ≤ B) →
    (¬ ∃ L : ℝ, Tendsto x atTop (nhds L)) →
    ∃ a b : ℝ, a < b ∧ (∀ N : ℕ, ∃ n ≥ N, b ≤ x n) ∧
      (∀ N : ℕ, ∃ n ≥ N, x n ≤ a)

def H2 : Prop :=
  ∀ (d C N : ℕ) (a b : ℝ), a < b →
    ∃ r : ℕ, ∀ (m : ℕ) (g : ℕ → ℕ),
      StrictMonoOn g (Set.Iic m) →
      Erdos41.NtupleCondition (g '' Set.Iic m) 3 →
      (∀ n ∈ Set.Icc N m, g n ≤ (d * (n + 1)) ^ 3) →
      (∀ k ∈ Set.Icc N m, ∀ D : Finset (ℕ × ℕ),
        (∀ p ∈ D, p.1 ∈ g '' Set.Iic m ∧ p.2 ∈ g '' Set.Iic m ∧ p.1 ≠ p.2 ∧
          p.1 ≤ p.2 + k ^ 3 ∧ p.2 ≤ p.1 + k ^ 3) → D.card ≤ C * k ^ 2) →
      ∀ u v : ℕ → ℕ,
        (∀ i < r, N ≤ u i ∧ 2 * u i < v i ∧ v i ≤ m ∧
          b * (((u i : ℕ) : ℝ) + 1) ^ 3 ≤ g (u i) ∧
          (g (v i) : ℝ) ≤ a * (((v i : ℕ) : ℝ) + 1) ^ 3) →
        (∀ i : ℕ, i + 1 < r → 2 * v i < u (i + 1)) → False

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R2.H2 := by
  intro osc bound f hf hA hd hC hdiv
  obtain ⟨d, _, hd⟩ := hd
  obtain ⟨C, hC⟩ := hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.and hC)
  let x (n : ℕ) : ℝ := (f n : ℝ) / ((n : ℝ) + 1) ^ 3
  have hx : ∀ᶠ n : ℕ in atTop, x n ≤ (d : ℝ) ^ 3 := by
    filter_upwards [hd] with n hn
    apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ) + 1) ^ 3)).2
    rw [← mul_pow]
    exact_mod_cast hn
  obtain ⟨a, b, hab, hi, lo⟩ := osc x (by intro n; unfold x; positivity)
    ⟨_, hx⟩ hdiv
  choose high hhigh using hi
  choose low hlow using lo
  let u : ℕ → ℕ := Nat.rec (high N)
    (fun _ t => high (max N (2 * low (2 * t + 1) + 1)))
  let v (i : ℕ) := low (2 * u i + 1)
  have hu (i : ℕ) : N ≤ u i ∧ b ≤ x (u i) := by
    cases i with
    | zero => exact hhigh N
    | succ j =>
      exact ⟨le_trans (le_max_left _ _) (hhigh _).1, (hhigh _).2⟩
  have hv (i : ℕ) : 2 * u i < v i ∧ x (v i) ≤ a := hlow _
  have hgap (i : ℕ) : 2 * v i < u (i + 1) :=
    le_trans (le_max_right N (2 * v i + 1)) (hhigh _).1
  obtain ⟨r, hr⟩ := bound d C N a b hab
  let m := (Finset.range r).sup v
  have sub : f '' Set.Iic m ⊆ Set.range f := by
    rintro _ ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩
  apply hr m f (hf.strictMonoOn _) _ _ _ u v _ (fun i _ => hgap i)
  · intro I J hI hJ
    exact hA I J (fun z hz => sub (hI z hz)) (fun z hz => sub (hJ z hz))
  · exact fun n hn => (hN n hn.1).1
  · intro k hk D hD
    apply (hN k hk.1).2 D
    intro p hp
    obtain ⟨h, h', rest⟩ := hD p hp
    exact ⟨sub h, sub h', rest⟩

  · intro i hi'
    have pos (n : ℕ) : 0 < ((n : ℝ) + 1) ^ 3 := by positivity
    exact ⟨(hu i).1, (hv i).1, Finset.le_sup (f := v) (Finset.mem_range.mpr hi'),
      (le_div_iff₀ (pos (u i))).1 (hu i).2,
      (div_le_iff₀ (pos (v i))).1 (hv i).2⟩

end OMA.R_Erdos41_erdos_41_R2_H2_R1
