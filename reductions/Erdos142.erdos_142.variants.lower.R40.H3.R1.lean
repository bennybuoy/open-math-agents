import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! A translate covering transfers a five-term van der Waerden bound to the
extremal size of progression-free subsets of an interval. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- Five-term van der Waerden bound on the scales needed here.
Equation (1.3) of Quasipolynomial Bounds for Arithmetic Progressions gives this
since every fixed power of log(j⁴) grows more slowly than j. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ color : ℕ → Fin (j ^ 4),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 5,
      a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ color (a + i * d) = color a

/-- Cover the interval by translates of any subset of density at least 1/j².
For N = 4^j, one uniform shift in [0,2N) covers each point with probability
|S|/(2N). With j⁴ independent shifts the expected number missed is at most N exp(-j²/2). -/
def H2 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) →
    4 ^ j ≤ S.card * j ^ 2 → ∃ t : Fin (j ^ 4) → ℕ,
      ∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ u, ∃ y ∈ S, x + t u = 4 ^ j + y

lemma density_bound (hc : H1) (ht : H2) :
    ∀ᶠ j : ℕ in atTop, r 5 (4 ^ j) * j ^ 2 ≤ 4 ^ j := by
  classical
  filter_upwards [hc, ht, eventually_gt_atTop 0] with j hjcolor hjcover hjpos
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := 5) (by decide) (4 ^ j)
  rw [hcard]
  by_contra! hlarge
  obtain ⟨t, cover⟩ := hjcover S hS hlarge.le
  let color (x : ℕ) : Fin (j ^ 4) :=
    if hx : x ∈ Finset.Icc 1 (4 ^ j) then (cover x hx).choose else ⟨0, by positivity⟩
  have lift (x : ℕ) (hx : x ∈ Finset.Icc 1 (4 ^ j)) :
      ∃ y ∈ S, x + t (color x) = 4 ^ j + y := by
    simpa only [color, dif_pos hx] using (cover x hx).choose_spec
  obtain ⟨a, d, hd, hap⟩ := hjcolor color
  have ha : a ∈ Finset.Icc 1 (4 ^ j) := by simpa using (hap 0 (by decide)).1
  obtain ⟨b, _, hbase⟩ := lift a ha
  apply (apFree_iff (by decide : 1 < 5)).mp hfree
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, he⟩ := hap i hi
  obtain ⟨y, hy, hxy⟩ := lift _ hx
  rw [he] at hxy
  change b + i * d ∈ S
  rwa [show b + i * d = y by omega]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H3 := by
  intro hc ht
  apply littleO_of_blockDensity (by decide : 1 < 5)
  intro δ hδ
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
  filter_upwards [density_bound hc ht, eventually_ge_atTop J, eventually_gt_atTop 0]
    with j hsize hj hjpos
  have hjR : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hscale : 1 ≤ (j : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hJ.le.trans (by exact_mod_cast hj))
  have hbound : (r 5 (4 ^ j) : ℝ) * (j : ℝ) ^ 2 ≤ (4 : ℝ) ^ j := by
    exact_mod_cast hsize
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hjR
  calc
    (j : ℝ) * r 5 (4 ^ j) * j = r 5 (4 ^ j) * (j : ℝ) ^ 2 := by ring
    _ ≤ (4 : ℝ) ^ j := hbound
    _ = 1 * (4 : ℝ) ^ j := (one_mul _).symm
    _ ≤ ((j : ℝ) * δ) * (4 : ℝ) ^ j := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = δ * (4 : ℝ) ^ j * j := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1
