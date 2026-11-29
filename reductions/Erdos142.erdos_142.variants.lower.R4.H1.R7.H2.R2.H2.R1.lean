import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2

/-! A cover of the cyclic group by translates of a dense set induces an interval
coloring. A monochromatic progression then lies in one translate, and shifting
it back gives a progression in the original set. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1

open Filter

/-- Covering by translates. For independent uniform shifts the expected number
of uncovered points is at most n * exp (-t * E.card / n), which is below one
under the stated hypothesis. -/
def H1 : Prop :=
  ∀ n t : ℕ, 0 < n → ∀ E : Finset (ZMod n),
    (n : ℝ) * Real.log n < (t : ℝ) * E.card →
    ∃ shift : Fin t → ZMod n, ∀ x : ZMod n, ∃ j : Fin t, x + shift j ∈ E

/-- A quantitative multicolor van der Waerden bound on intervals.
The quasipolynomial interval estimate of Theorem 1.1 of Quasipolynomial
Bounds for Arithmetic Progressions implies this by taking a largest color
class, whose density is at least the reciprocal of the number of colors. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
    (t : ℝ) ≤ Real.log n ^ 4 → ∀ color : ℕ → Fin t,
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d < n ∧ color (a + i * d) = color a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H2 := by
  classical
  intro cover mono K
  let k := max K 3
  have hk : 3 ≤ k := le_max_right _ _
  refine ⟨k, le_max_left _ _, 1, zero_lt_one, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mono k hk, hlog.eventually_ge_atTop 2] with p hmono hlogp
  intro hp E hfree
  by_contra! hlarge
  let L := Real.log (p : ℝ)
  have hL : 2 ≤ L := hlogp
  have hLpos : 0 < L := by linarith
  have hsize : (p : ℝ) / L ^ 2 < E.card := by
    simpa [L, one_add_one_eq_two, Real.rpow_two] using hlarge
  let t := ⌈L ^ 3⌉₊
  have ht : L ^ 3 ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) ≤ L ^ 4 := calc
    (t : ℝ) ≤ L ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 3)).le
    _ ≤ L ^ 3 + L ^ 3 := by
      gcongr
      exact one_le_pow₀ (by linarith)
    _ ≤ L ^ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (pow_nonneg hLpos.le 3)]
  have hcover : (p : ℝ) * L < (t : ℝ) * E.card := calc
    (p : ℝ) * L < ((E.card : ℝ) * L ^ 2) * L :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hsize) hLpos
    _ = L ^ 3 * E.card := by ring
    _ ≤ (t : ℝ) * E.card := mul_le_mul_of_nonneg_right ht (by positivity)
  obtain ⟨shift, hshift⟩ := cover p t hp.pos E hcover
  choose label hlabel using hshift
  obtain ⟨a, d, hd, hterms⟩ := hmono t ht' (fun x => label (x : ZMod p))
  have hstep := (hterms 1 (by omega)).1
  simp only [one_mul] at hstep
  have hd' : (d : ZMod p) ≠ 0 := fun hz =>
    (show d < p by omega).not_ge (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp hz))
  apply hfree
  refine ⟨(a : ZMod p) + shift (label a), d, hd', ?_⟩
  intro i hi
  have hmem := hlabel ((a + i * d : ℕ) : ZMod p)
  rw [(hterms i hi).2] at hmem
  simpa only [Nat.cast_add, Nat.cast_mul, add_right_comm] using hmem

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1
