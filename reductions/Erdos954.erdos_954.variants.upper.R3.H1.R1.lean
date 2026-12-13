import OMAReductions.R_Erdos954_erdos_954_variants_upper_R3

open MeasureTheory
open scoped NNReal

namespace OMA.R_Erdos954_erdos_954_variants_upper_R3_H1_R1

/-- Exclude open gaps of the support accumulating at the origin. -/
def H1 : Prop :=
  ∀ μ : Measure ℝ≥0,
    let pairs := fun x : ℝ≥0 =>
      ((μ.prod μ).real {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}) / 2
    IsLocallyFiniteMeasure μ → μ {0} = 0 →
    (∀ x y : ℝ≥0, x ≤ y → μ.real (Set.Ioc x y) ≤ 16 * Real.sqrt ((y : ℝ) - x)) →
    (∀ x : ℝ≥0, (x : ℝ) ≤ pairs x) →
    (∀ x ∈ μ.support, pairs x = (x : ℝ)) →
    ∃ a : ℝ≥0, 0 < a ∧ Set.Icc 0 a ⊆ μ.support

/- On [0,a], local convolution square root uniqueness (Titchmarsh applied
to the difference and sum with the model measure) identifies μ with the
model. Up to 2a the difference measure has zero self-convolution, so the
pair excess is a positive constant times the Abel integral of the CDF
difference. Applying the Abel integral again gives a primitive of that
difference. At a zero of the nonnegative excess its Abel integral has
nonpositive left derivative, by the decreasing kernel and the vanishing
of the excess at the endpoint (use continuity of the CDF difference to
obtain little-o of the square root for the endpoint increment). -/
/-- One-sided Abel inversion at a contact point, without any support condition. -/
def H2 : Prop :=
  ∀ μ : Measure ℝ≥0,
    let pairs := fun x : ℝ≥0 =>
      ((μ.prod μ).real {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}) / 2
    IsLocallyFiniteMeasure μ → μ {0} = 0 →
    (∀ x y : ℝ≥0, x ≤ y → μ.real (Set.Ioc x y) ≤ 16 * Real.sqrt ((y : ℝ) - x)) →
    ∀ a x : ℝ≥0, 0 < a → x ≤ a + a →
    (∀ t ≤ a, pairs t = (t : ℝ)) →
    (∀ t ≤ x, (t : ℝ) ≤ pairs t) → pairs x = (x : ℝ) →
    μ.real (Set.Iic x) ≤ (Real.sqrt (8 / Real.pi) * Real.sqrt x)

/-- Stochastic comparison in each coordinate of the triangle, followed
by the beta integral for the square-root model. -/
def H3 : Prop :=
  ∀ μ : Measure ℝ≥0,
    let pairs := fun x : ℝ≥0 =>
      ((μ.prod μ).real {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}) / 2
    IsLocallyFiniteMeasure μ →
    ∀ x : ℝ≥0, (∀ t ≤ x, μ.real (Set.Iic t) ≤ (Real.sqrt (8 / Real.pi) * Real.sqrt t)) → pairs x ≤ (x : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos954_erdos_954_variants_upper_R3.H1 := by
  intro seed contact compare μ
  dsimp only
  intro fin zero localBound lower reset
  let pairs := fun x : ℝ≥0 =>
      ((μ.prod μ).real {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≤ x}) / 2
  obtain ⟨a, ha, hs⟩ := seed μ fin zero localBound lower reset
  have extend : ∀ b : ℝ≥0, 0 < b → (∀ t ≤ b, pairs t = (t : ℝ)) →
      ∀ x ≤ b + b, pairs x = (x : ℝ) := by
    intro b hb he x hx
    refine le_antisymm (compare μ fin x ?_) (lower x)
    intro t ht
    obtain ⟨y, ⟨hy, hys⟩, hmax⟩ :=
      (isCompact_Icc.inter_right μ.isClosed_support :
        IsCompact (Set.Icc (0 : ℝ≥0) t ∩ μ.support)).exists_isGreatest
        ⟨0, ⟨le_rfl, bot_le⟩, hs ⟨le_rfl, ha.le⟩⟩
    have sub : Set.Iic t ≤ᵐ[μ] Set.Iic y := by
      filter_upwards [μ.support_mem_ae] with z hz
      intro hzt
      exact hmax ⟨⟨bot_le, hzt⟩, hz⟩
    calc
      μ.real (Set.Iic t) ≤ μ.real (Set.Iic y) :=
        ENNReal.toReal_mono (by rw [← Set.Icc_bot]; exact isCompact_Icc.measure_lt_top.ne) (measure_mono_ae sub)
      _ ≤ (Real.sqrt (8 / Real.pi) * Real.sqrt y) := contact μ fin zero localBound b y hb
        (hy.2.trans (ht.trans hx)) he (fun u _ => lower u) (reset y hys)
      _ ≤ (Real.sqrt (8 / Real.pi) * Real.sqrt t) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hy.2)) (Real.sqrt_nonneg _)
  have reach : ∀ n : ℕ, ∀ t ≤ a + n • a, pairs t = (t : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_smul, add_zero]
      exact fun t ht => reset t (hs ⟨bot_le, ht⟩)
    | succ n ih =>
      intro t ht
      rw [succ_nsmul, ← add_assoc] at ht
      exact extend _ (ha.trans_le le_self_add) ih t
        (ht.trans (add_le_add_right le_self_add _))
  obtain ⟨n, hn⟩ := exists_lt_nsmul ha (1 : ℝ≥0)
  have h := reach n 1 (hn.le.trans le_add_self)
  simpa only [NNReal.coe_one] using h.le

end OMA.R_Erdos954_erdos_954_variants_upper_R3_H1_R1
