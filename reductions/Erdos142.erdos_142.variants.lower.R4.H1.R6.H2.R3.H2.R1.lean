import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3

/-! A square-root scale density increment and its iteration over smaller prime groups. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1

open Filter

/-- The density increment input. Above the threshold, a set avoiding progressions
has sixteen times its ambient density on some affine copy of a short interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      1 < (E.card / (p : ℝ)) * Real.log (p : ℝ) ^ s →
      ∃ a d : ZMod p, d ≠ 0 ∧
        let n := p.sqrt + 1
        16 * (E.card / (p : ℝ)) ≤
          ((Finset.range n).filter (fun i : ℕ => a + (i : ZMod p) * d ∈ E)).card / (n : ℝ)

/-- Transfer the occupied indices of an affine interval to a smaller prime group.
Bertrand's postulate gives a prime between twice and four times the interval
length. In this range consecutive gaps lift uniquely, preserving freeness. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k : ℕ, 4 ≤ k → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    ∀ a d : ZMod p, d ≠ 0 →
    let n := p.sqrt + 1
    ∃ q : ℕ, q.Prime ∧ q < p ∧ p ≤ q ^ 2 ∧ ∃ F : Finset (ZMod q),
      (¬ ∃ b e : ZMod q, e ≠ 0 ∧ ∀ i : ℕ, i < k → b + (i : ZMod q) * e ∈ F) ∧
      ((Finset.range n).filter (fun i : ℕ => a + (i : ZMod p) * d ∈ E)).card / (n : ℝ) ≤
        4 * (F.card / (q : ℝ))

lemma log_power_loss {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hsize : p ≤ q ^ 2)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2) :
    Real.log (p : ℝ) ^ s ≤ 4 * Real.log (q : ℝ) ^ s := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
  have hlog := Real.log_le_log hpos (show (p : ℝ) ≤ (q : ℝ) ^ 2 by exact_mod_cast hsize)
  rw [Real.log_pow] at hlog
  have htwo : (2 : ℝ) ^ s ≤ 4 := by
    calc (2 : ℝ) ^ s ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs'
         _ = 4 := by norm_num
  calc Real.log (p : ℝ) ^ s ≤ (2 * Real.log (q : ℝ)) ^ s :=
         Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by simpa using hlog) hs
       _ = (2 : ℝ) ^ s * Real.log (q : ℝ) ^ s := Real.mul_rpow (by norm_num) hqlog
       _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hqlog _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3.H2 := by
  intro increment transfer k hk
  obtain ⟨s, hs, hs2, hinc⟩ := increment k hk
  obtain ⟨P, hP⟩ := eventually_atTop.mp (hinc.and transfer)
  let C : ℝ := max 1 (Real.log ((P : ℝ) + 2) ^ s)
  have hC : 1 ≤ C := le_max_left _ _
  have bound (p : ℕ) (hp : p.Prime) (E : Finset (ZMod p))
      (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
      E.card / (p : ℝ) * Real.log (p : ℝ) ^ s ≤ C := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
      by_cases hlarge : P ≤ p
      · by_cases hsmall : E.card / (p : ℝ) * Real.log (p : ℝ) ^ s ≤ 1
        · exact hsmall.trans hC
        obtain ⟨a, d, hd, hg⟩ := (hP p hlarge).1 hp E hfree (lt_of_not_ge hsmall)
        obtain ⟨q, hq, hlt, hsize, F, hF, hlocal⟩ :=
          (hP p hlarge).2 hp k hk E hfree a d hd
        have hratio : 4 * (E.card / (p : ℝ)) ≤ F.card / (q : ℝ) := by
          linarith only [hg.trans hlocal]
        calc E.card / (p : ℝ) * Real.log (p : ℝ) ^ s
            ≤ E.card / (p : ℝ) * (4 * Real.log (q : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left (log_power_loss hp hq hsize (by linarith) hs2) (by positivity)
          _ = (4 * (E.card / (p : ℝ))) * Real.log (q : ℝ) ^ s := by ring
          _ ≤ F.card / (q : ℝ) * Real.log (q : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right hratio
              (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_le)) _)
          _ ≤ C := ih q hlt hq F hF
      · let _ : NeZero p := ⟨hp.ne_zero⟩
        have hcard : E.card ≤ p := by simpa using Finset.card_le_univ E
        have hden : E.card / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr (by exact_mod_cast hcard)
        have hle : (p : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hlarge)
        calc E.card / (p : ℝ) * Real.log (p : ℝ) ^ s ≤ Real.log (p : ℝ) ^ s :=
               mul_le_of_le_one_left (Real.rpow_nonneg hlog _) hden
             _ ≤ Real.log ((P : ℝ) + 2) ^ s :=
               Real.rpow_le_rpow hlog (Real.log_le_log hp0 (by linarith)) (by linarith)
             _ ≤ C := le_max_right _ _

  let ε := (s - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε, ?_⟩
  have hlim : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually_ge_atTop C] with p hfactor
  intro hp E hfree
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h := (bound p hp E hfree).trans hfactor
  have hsplit : s = (1 + ε) + ε := by dsimp [ε]; ring
  rw [hsplit, Real.rpow_add hlog, ← mul_assoc] at h
  have hunit : E.card / (p : ℝ) * Real.log (p : ℝ) ^ (1 + ε) ≤ 1 :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using h) (Real.rpow_pos_of_pos hlog ε)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mpr
  rw [div_mul_eq_mul_div₀, div_le_one hp0] at hunit
  exact hunit

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1
