import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R2

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R11

/-- Restriction to a progression preserves the extremal cardinality bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k →
    ∀ M a d : ℕ, 0 < d → ((Finset.Icc 1 M).filter (fun i => a + i * d ∈ S)).card ≤ r k M

/-- A density increment on some progression, with a loss of m scales.
Only sets above the specified density floor need to be considered. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop, ∀ i : ℕ,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ (i + m)) →
    (S : Set ℕ).IsAPOfLengthFree k →
    c < (m : ℝ) * ((S.card : ℝ) / (4 : ℝ) ^ (i + m)) →
    ∃ a d : ℕ, 0 < d ∧
      (3 / 2 : ℝ) * ((S.card : ℝ) / (4 : ℝ) ^ (i + m)) ≤
        (((Finset.Icc 1 (4 ^ i)).filter (fun t => a + t * d ∈ S)).card : ℝ) / (4 : ℝ) ^ i

lemma restriction : H1 := by
  intro k hk S hf M a d hd
  apply card_le_r (Finset.filter_subset _ _)
  rw [apFree_iff (by omega : 1 < k)] at hf ⊢
  rintro ⟨b, e, he, h⟩
  refine hf ⟨a + b * d, e * d, by positivity, fun t ht => ?_⟩
  simpa only [Finset.mem_coe, add_mul, mul_assoc, add_assoc] using (Finset.mem_filter.mp (h t ht)).2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2.H2 := by
  intro hrest hinc k hk η hη
  let D (i : ℕ) : ℝ := (r k (4 ^ i) : ℝ) / (4 : ℝ) ^ i
  have ha : Antitone D := blockDensity_antitone (by omega)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hinc k hk (η / 6) (by positivity))
  filter_upwards [eventually_ge_atTop (2 * M + 2)] with n hn
  intro j hj
  change (n : ℝ) * D j ≤ η at hj
  change 2 * (n : ℝ) * D (j + n) ≤ η
  by_contra! h
  let m := n / 2
  have hm : M ≤ m := by dsimp [m]; omega
  have hn' : (n : ℝ) ≤ 3 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 3 * m by dsimp [m]; omega)
  have hz : 0 ≤ D (j + n) := by unfold D; positivity
  have floorBound : η / 6 < (m : ℝ) * D (j + n) := by
    linarith [mul_le_mul_of_nonneg_right hn' hz]
  have step (i : ℕ) (hi : i + m ≤ j + n) : 3 / 2 * D (i + m) ≤ D i := by
    obtain ⟨S, hs, hf, hc⟩ := exists_maximizer (by omega : 1 < k) (4 ^ (i + m))
    have hb := floorBound.trans_le (mul_le_mul_of_nonneg_left (ha hi)
      (Nat.cast_nonneg (α := ℝ) m))
    unfold D at hb ⊢
    rw [hc] at hb ⊢
    obtain ⟨a, d, hd, ht⟩ := hM m hm i S hs hf hb
    exact ht.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hrest k hk S hf _ a d hd)) (by positivity))
  have hi : j + m + m ≤ j + n := by dsimp [m]; omega
  have bound : 2 * D (j + n) ≤ D j := by
    linarith [ha hi, step j (by omega), step (j + m) hi]
  exact h.not_ge (by linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) n)])

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R2
