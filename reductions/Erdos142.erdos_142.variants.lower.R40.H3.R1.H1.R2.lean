import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R2

open Erdos142 R_Erdos142_erdos_142_variants_lower_R40

/-- Above a logarithmic threshold, passing to the square-root scale
allows a fourfold density increment. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 ((4 ^ (2 ^ (j+1) : ℕ))) →
    (S : Set ℕ).IsAPOfLengthFree 5 → C * (1/4 : ℝ)^j < ((S.card : ℝ) / (4 : ℝ) ^ (2 ^ (j+1) : ℕ)) →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 ((4 ^ (2 ^ j : ℕ))) ∧ (T : Set ℕ).IsAPOfLengthFree 5 ∧
      4 * ((S.card : ℝ) / (4 : ℝ) ^ (2 ^ (j+1) : ℕ)) ≤ ((T.card : ℝ) / (4 : ℝ) ^ (2 ^ j : ℕ))

/-- Geometric block comparison for nonnegative series. -/
def H2 : Prop :=
  ∀ (w u : ℕ → ℝ), (∀ x : ℕ, 0 ≤ w x) → Summable u →
    (∀ j : ℕ, ∑ x ∈ Finset.Ioc (4^j) (4^(j+1)), w x ≤ u j) → Summable w

lemma decay (h : H1) :
    let D := fun n : ℕ => (r 5 (4^n) : ℝ) / (4 : ℝ)^n
    ∃ K : ℝ, ∀ j : ℕ, D (2^j) ≤ K * (1/4 : ℝ)^j := by
  intro D
  obtain ⟨C, _, hC⟩ := h
  let K := max (D 1) (4*C)
  refine ⟨K, fun j => ?_⟩
  induction j with
  | zero => simp [K]
  | succ j ih =>
    obtain ⟨S, hS, hf, he⟩ := exists_maximizer (by decide : 1 < 5) ((4 ^ (2 ^ (j+1) : ℕ)))
    have e : D (2^(j+1)) = ((S.card : ℝ) / (4 : ℝ) ^ (2 ^ (j+1) : ℕ)) := by
      unfold D
      rw [he]
    rw [e, pow_succ (1/4 : ℝ)]
    rcases le_or_gt (((S.card : ℝ) / (4 : ℝ) ^ (2 ^ (j+1) : ℕ))) (C * (1/4 : ℝ)^j) with hs | hs
    · have hb := mul_le_mul_of_nonneg_right (show 4*C ≤ K from le_max_right _ _)
        (show 0 ≤ (1/4 : ℝ)^j by positivity)
      linarith
    obtain ⟨T, hT, ht, hinc⟩ := hC j S hS hf hs
    have ht' : ((T.card : ℝ) / (4 : ℝ) ^ (2 ^ j : ℕ)) ≤ D (2^j) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_r hT ht
    linarith

lemma series (h : H1) : Summable (fun n : ℕ => (r 5 (4^n) : ℝ) / (4 : ℝ)^n) := by
  let D := fun n : ℕ => (r 5 (4^n) : ℝ) / (4 : ℝ)^n
  change Summable D
  obtain ⟨K, hK⟩ := decay h
  have hn (n : ℕ) : 0 ≤ D n := by unfold D; positivity
  apply (summable_condensed_iff_of_nonneg hn
    (fun _ _ _ hmn => blockDensity_antitone (by decide : 1 < 5) hmn)).mp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hn _)) ?_
    (summable_geometric_two.mul_left K)
  intro j
  calc
    _ ≤ (2 : ℝ)^j * (K * (1/4 : ℝ)^j) :=
      mul_le_mul_of_nonneg_left (hK j) (by positivity)
    _ = K * (1/2 : ℝ)^j := by rw [mul_left_comm, ← mul_pow]; norm_num

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1.H1 := by
  classical
  intro h b A hf
  let D := fun n : ℕ => (r 5 (4^n) : ℝ) / (4 : ℝ)^n
  let w := A.indicator (fun x => (x : ℝ)⁻¹)
  apply b w _ (fun x => Set.indicator_nonneg (fun i _ => by positivity) x)
    ((series h).mul_left 4)
  intro j
  let I := Finset.Ioc (4^j) (4^(j+1) : ℕ)
  let S := I.filter (· ∈ A)
  have hc : S.card ≤ r 5 (4^(j+1)) := by
    apply card_le_r
    · intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
    · exact fun T hT hp => hf T (fun x hx => (Finset.mem_filter.mp (hT hx)).2) hp
  calc
    _ = ∑ x ∈ S, (x : ℝ)⁻¹ := by simp [S, I, w, Set.indicator, Finset.sum_filter]
    _ ≤ ∑ _x ∈ S, ((4 : ℝ)^j)⁻¹ := by
      apply Finset.sum_le_sum
      intro x hx
      apply inv_anti₀ (by positivity)
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1.le
    _ = (S.card : ℝ) / (4 : ℝ)^j := by simp [div_eq_mul_inv]
    _ ≤ (r 5 (4^(j+1)) : ℝ) / (4 : ℝ)^j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ 4 * D j := by
      have hm : D (j+1) ≤ D j := blockDensity_antitone (by decide : 1 < 5) (Nat.le_succ j)
      apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4))
      unfold D
      rw [pow_succ (4 : ℝ)]
      apply le_of_eq
      field_simp

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R2
