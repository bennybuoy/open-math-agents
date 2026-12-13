import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2

open Filter
namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2_H2_R2

/-- Lower linear sieve estimate for the shifted primes. -/
def H1 : Prop :=
  let sifted (N : ℕ) : Finset ℕ :=
    (Finset.range (N + 1)).filter fun k =>
      (6*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N ∧
        2*N < (12*k+1).minFac ^ 8
  ∀ᶠ N : ℕ in atTop, (14/5 : ℝ) * N ≤
    ((sifted N).card : ℝ) * Real.log N ^ 2

/-- Buchstab correction grouped by least prime divisor. This upper bound
is the difficult distribution estimate, including divisors near the square root. -/
def H2 : Prop :=
  let sifted (N : ℕ) : Finset ℕ :=
    (Finset.range (N + 1)).filter fun k =>
      (6*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N ∧
        2*N < (12*k+1).minFac ^ 8
  ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ (Finset.range (N+1)).filter (fun d =>
        d.Prime ∧ 2*N < d^8 ∧ d^2 ≤ 2*N),
      (((sifted N).filter (fun k => (12*k+1).minFac = d)).card : ℝ)) *
      Real.log N ^ 2 ≤ (12/5 : ℝ) * N

/-- Elementary cutoff for the least divisor of a composite. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → m.minFac ^ 2 ≤ m

theorem cutoff : H3 := by
  intro m hm hp
  exact Nat.minFac_sq_le_self (by omega) hp

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2.H2 := by
  intro hs hb hc
  unfold H1 at hs
  unfold H2 at hb
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2.H2
  dsimp only at hs hb
  filter_upwards [hs, hb, eventually_ge_atTop 3] with N hS hB hN
  let sifted (N : ℕ) : Finset ℕ :=
    (Finset.range (N + 1)).filter fun k =>
      (6*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N ∧
        2*N < (12*k+1).minFac ^ 8
  let D := (Finset.range (N+1)).filter (fun d =>
    d.Prime ∧ 2*N < d^8 ∧ d^2 ≤ 2*N)
  let B := fun d : ℕ => (sifted N).filter (fun k => (12*k+1).minFac = d)
  let P := (Finset.range (N+1)).filter (fun k =>
    (6*k+1).Prime ∧ (12*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N)
  have sub : sifted N ⊆ P ∪ D.biUnion B := by
    intro k hk
    obtain ⟨hr,hq,hl,hu,hf⟩ := Finset.mem_filter.mp hk
    by_cases hp : (12*k+1).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hq,hp,hl,hu⟩)
    have hsq := (hc (12*k+1) (by omega) hp).trans (show 12*k+1 ≤ 2*N by omega)
    have hd : (12*k+1).minFac ≤ N := by
      by_contra! h
      nlinarith
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(12*k+1).minFac,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.minFac_prime (by omega), hf, hsq⟩, Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  have hcard : (sifted N).card ≤ P.card + ∑ d ∈ D, (B d).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hr : ((sifted N).card : ℝ) ≤ (P.card : ℝ) + ∑ d ∈ D, ((B d).card : ℝ) := by
    exact_mod_cast hcard
  change (N : ℝ) / 3 ≤ (P.card : ℝ) * Real.log N ^ 2
  change (∑ d ∈ D, ((B d).card : ℝ)) * Real.log N ^ 2 ≤ (12/5 : ℝ) * N at hB
  linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.log N)), Nat.cast_nonneg (α := ℝ) N]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2_H2_R2
