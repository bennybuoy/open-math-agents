import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! Shift a maximizing set from each scale into a separate interval. The reciprocal
mass of their union controls every partial sum of the extremal block densities. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R40
open scoped Topology

/-- The reciprocal-sum progression theorem restricted to separated intervals. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) →
    ¬ Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹)) →
    ∀ k : ℕ, 6 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Bounded partial sums force a decreasing nonnegative sequence to decay faster than 1/n. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Antitone u →
    (∃ C : ℝ, ∀ m : ℕ, ∑ j ∈ Finset.range m, u j ≤ C) →
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 0)

/-- Any progression in the infinite union would already lie in finitely many blocks. -/
lemma free_shifted_union {k : ℕ} (hk : 3 ≤ k) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    ({x | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))} : Set ℕ).IsAPOfLengthFree k := by
  classical
  have hk' : 1 < k := by omega
  apply (apFree_iff hk').mpr
  rintro ⟨a, d, hd, h⟩
  change ∀ i < k, ∃ j : ℕ, a + i * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) at h
  choose! J hJ using h
  let I := (Finset.range k).image J
  apply (apFree_iff hk').mp (shifted_blocks_free hk I B hB hf)
  exact ⟨a, d, hd, fun i hi => Finset.mem_biUnion.mpr
    ⟨J i, Finset.mem_image_of_mem J (Finset.mem_range.mpr hi), hJ i hi⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H4 := by
  classical
  intro hrec hdecay k hk
  have hk' : 1 < k := by omega
  choose B hB hf hcard using fun j : ℕ => exists_maximizer hk' (4 ^ j)
  let block := fun j : ℕ => (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ block j}
  let w := A.indicator (fun x : ℕ => (x : ℝ)⁻¹)
  have hsupp : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
    rintro x ⟨j, hx⟩
    exact ⟨j, mem_shiftBlock_bounds (hB j) hx⟩
  have hw : Summable w := by
    by_contra h
    exact (apFree_iff hk').mp (free_shifted_union (by omega : 3 ≤ k) B hB hf)
      (hrec A hsupp h k hk)
  let u := fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  have hu (j : ℕ) : u j / 5 ≤ ∑ x ∈ block j, w x := by
    calc
      u j / 5 = ((B j).card : ℝ) / (5 * (4 : ℝ) ^ j) := by
        simp only [u, hcard, div_div, mul_comm (5 : ℝ)]
      _ ≤ ∑ x ∈ block j, (x : ℝ)⁻¹ := shiftBlock_reciprocal_lower (hB j)
      _ = _ := Finset.sum_congr rfl fun x hx =>
        (Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) (fun n : ℕ => (n : ℝ)⁻¹)).symm
  have hbound (m : ℕ) : (∑ j ∈ Finset.range m, u j) / 5 ≤ ∑' x, w x := by
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ j ∈ Finset.range m, ∑ x ∈ block j, w x :=
        Finset.sum_le_sum fun j _ => hu j
      _ = ∑ x ∈ (Finset.range m).biUnion block, w x :=
        (Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint _ B hB)).symm
      _ ≤ _ := hw.sum_le_tsum _ fun x _ => Set.indicator_nonneg (fun _ _ => by positivity) x
  have hlim := hdecay u (fun j => by dsimp [u]; positivity) (blockDensity_antitone hk')
    ⟨(∑' x, w x) * 5, fun m => (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mp (hbound m)⟩
  apply littleO_of_blockDensity hk'
  intro δ hδ
  exact (hlim.eventually (gt_mem_nhds hδ)).mono fun _ hx => le_of_lt hx

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1
