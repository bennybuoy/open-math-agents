import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1

namespace OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R2

open scoped BigOperators

/-- A sparse portion of a large set generates a long progression of subset sums.
The initial term need not be divisible by the step. -/
def H1 : Prop := ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ e : ℕ, B.card < 4 * (N.log2 + 1) * e → 2 ≤ e →
        B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ e ∣ b)).card) →
      C^3 * N * (Nat.log 3 N)^(3*D) < B.card^3 →
      ∃ A : Finset ℕ, A ⊆ B ∧ ∃ a d k : ℕ, 0 < d ∧
        2 * (N.log2 + 1) * (A.card + d) ≤ B.card ∧
        4 * (p * d) ≤ k * k ∧ 16 * (B.card * N) ≤ k * k * (k * k) ∧
        ∀ i : ℕ, i ≤ k * k → ∃ S ⊆ A, (∑ b ∈ S, b) = a + d * i

/-- Subset sums cover every residue if at least d elements escape each
proper subgroup of the cyclic group of order d. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∀ R : Finset ℕ,
    (∀ e : ℕ, 2 ≤ e → e ∣ d → d ≤ (R.filter (fun b => ¬ e ∣ b)).card) →
    ∀ a : ℕ, ∃ T ⊆ R, d ∣ (a + ∑ b ∈ T, b)

theorem main : H1 → H2 → OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1.H2 := by
  rintro ⟨D, C, hD, hC, hlarge⟩ hmod
  refine ⟨D, C, hD, hC, ?_⟩
  filter_upwards [hlarge] with N hN
  intro p hp B hB hdiv _hprog hfree
  by_contra! hsize
  obtain ⟨A, hA, a, d, k, hd, hbudget, hw, hk, hap⟩ := hN p hp B hB (fun e _ => hdiv e) hsize
  have hres : ∀ e : ℕ, 2 ≤ e → e ∣ d →
      d ≤ ((B \ A).filter (fun b => ¬ e ∣ b)).card := by
    intro e he _
    have hcount := Nat.le_of_mul_le_mul_left (hbudget.trans (hdiv e he))
      (by positivity)
    have hsub : B.filter (fun b => ¬ e ∣ b) ⊆ A ∪ ((B \ A).filter (fun b => ¬ e ∣ b)) := by
      intro b hb
      obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
      by_cases hbA : b ∈ A
      · exact Finset.mem_union_left _ hbA
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, hbe⟩)
    exact Nat.le_of_add_le_add_left
      (hcount.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)))
  obtain ⟨T, hT, q, hq⟩ := hmod d hd (B \ A) hres a
  have combine (i : ℕ) (hi : i ≤ k * k) :
      ∃ U ⊆ B, (∑ b ∈ U, b) = d * (q + i) := by
    obtain ⟨S, hS, hs⟩ := hap i hi
    have hdis : Disjoint S T := Finset.disjoint_left.mpr fun b hb ht =>
      (Finset.mem_sdiff.mp (hT ht)).2 (hS hb)
    refine ⟨S ∪ T, Finset.union_subset (hS.trans hA)
      (hT.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.sum_union hdis, hs, Nat.mul_add, ← hq]
    omega
  obtain ⟨U, hU, hu⟩ := combine 0 (Nat.zero_le _)
  have hb : p * d * q ≤ B.card * N := by
    rw [Nat.add_zero] at hu
    rw [Nat.mul_assoc, ← hu, Finset.mul_sum]
    calc
      _ ≤ ∑ _b ∈ U, N := by
        apply Finset.sum_le_sum
        intro b h
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp).mp (Finset.mem_Icc.mp (hB (hU h))).2
      _ = U.card * N := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hU)
  have hbase : 16 * (p * d) * q ≤ k * k * (k * k) := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 16 hb).trans hk
  obtain ⟨z, hlo, hhi⟩ :=
    OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1.next_weighted_square
      (p * d) q k (Nat.mul_pos hp hd) hw hbase
  obtain ⟨V, hV, hv⟩ := combine (p * d * (z * z) - q) (by omega)
  rw [Nat.add_sub_of_le hlo.le] at hv
  have hne : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hv
    exact (Nat.mul_pos hd (Nat.zero_lt_of_lt hlo)).ne' hv.symm
  apply hfree V hV hne (d * z)
  rw [hv]
  ring

end OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R2
