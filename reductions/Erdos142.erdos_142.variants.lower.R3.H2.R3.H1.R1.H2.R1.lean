import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1

/-!
The divergent reciprocal sum theorem for four terms (OpenAI, Quasipolynomial
Bounds for Arithmetic Progressions, Corollary 1.2) supplies the infinite
integer input. The cyclic window estimate also occurs in reduction
Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R3.

Pack an extremal integer set of each length 4^j into the interval
(4 * 4^j, 5 * 4^j]. A progression-free cyclic set of density α forces
each block with 4^j ≤ p to contribute at least α / 5 in reciprocal mass.
The last half of these scales lies in a tail of a single convergent series.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1

open Finset Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3
  (apFree_iff exists_maximizer shifted_blocks_free shiftBlock_reciprocal_lower
   shiftBlocks_pairwiseDisjoint mem_shiftBlock_bounds)

/-- The four-term case of the divergent reciprocal sum theorem, in contrapositive form. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.IsAPOfLengthFree 4 →
    Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹))

/-- Sampling all translates of a length M interval bounds the cyclic density
by the extremal interval density. The condition M ≤ p keeps a positive
integer common difference from vanishing on reduction modulo p. -/
def H2 : Prop :=
  ∀ (p M : ℕ), p.Prime → 0 < M → M ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    M * E.card ≤ p * r 4 M

/-- Pack maximizers at every scale into one progression-free set. Each finite
progression in the union would already occur in a finite subunion. -/
lemma pack_blocks (B : ℕ → Finset ℕ) (hb : ∀ j, B j ⊆ Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree 4) :
    let block := fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j))
    ({x | ∃ j, x ∈ block j} : Set ℕ).IsAPOfLengthFree 4 := by
  dsimp only
  apply (apFree_iff (by decide : 1 < 4)).2
  rintro ⟨a, d, hd, h⟩
  have hw (i : Fin 4) : ∃ j, a + i.val * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) :=
    h i.val i.isLt
  choose J hJ using hw
  let I := Finset.univ.image J
  apply (apFree_iff (by decide : 1 < 4)).1 (shifted_blocks_free (by decide) I B hb hf)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  exact mem_biUnion.mpr ⟨J ⟨i, hi⟩, mem_image_of_mem J (mem_univ _), hJ ⟨i, hi⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1.H2 := by
  classical
  intro hrec hsample δ hδ
  choose B hb hf hcard using fun j : ℕ => exists_maximizer (by decide : 1 < 4) (4 ^ j)
  let block (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ block j}
  have hsum := hrec A (pack_blocks B hb hf)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let ε : ℝ := δ / (20 * Real.log 4)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsum ε hε
  filter_upwards [eventually_ge_atTop (4 ^ (2 * (s.sup id + 1)))] with p hp hprime E _ _ hdense _
  by_contra hfree
  let n := Nat.log 4 p
  have hn : 2 * (s.sup id + 1) ≤ n := Nat.le_log_of_pow_le (by decide) hp
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpp
  let I := Ioc (n / 2) n
  let U := I.biUnion block
  have hdisj : Disjoint U s := by
    apply Finset.disjoint_left.mpr
    intro x hx hxs
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    have hjlo := (mem_Ioc.mp hj).1
    have hxlo := (mem_shiftBlock_bounds (hb j) hxj).1
    have hpow : j < 4 ^ j := Nat.lt_pow_self (by decide : 1 < 4)
    have hxup : x ≤ s.sup id := Finset.le_sup (f := id) hxs
    omega
  have hmass : (∑ x ∈ U, (x : ℝ)⁻¹) < ε := by
    have ht := hs U hdisj
    have he : ∑ x ∈ U, A.indicator (fun y : ℕ => (y : ℝ)⁻¹) x =
        ∑ x ∈ U, (x : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx
      exact Set.indicator_of_mem (show x ∈ A from ⟨j, hxj⟩) _
    rw [he, Real.norm_eq_abs] at ht
    exact (le_abs_self _).trans_lt ht
  have hblock (j : ℕ) (hj : j ∈ I) :
      (E.card : ℝ) / (5 * p) ≤ ∑ x ∈ block j, (x : ℝ)⁻¹ := by
    have hMp : 4 ^ j ≤ p := (Nat.pow_le_pow_right (by decide : 0 < 4)
      (mem_Ioc.mp hj).2).trans (Nat.pow_log_le_self 4 hpp.ne')
    have havg := hsample p (4 ^ j) (Fact.out : p.Prime) (by positivity) hMp E hfree
    rw [hcard] at havg
    have hR : (4 : ℝ) ^ j * E.card ≤ (p : ℝ) * (B j).card := by exact_mod_cast havg
    apply le_trans _ (shiftBlock_reciprocal_lower (hb j))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hR]
  have hlower : (I.card : ℝ) * ((E.card : ℝ) / (5 * p)) ≤ ∑ x ∈ U, (x : ℝ)⁻¹ := by
    calc
      _ = ∑ _j ∈ I, (E.card : ℝ) / (5 * p) := by simp
      _ ≤ ∑ j ∈ I, ∑ x ∈ block j, (x : ℝ)⁻¹ := sum_le_sum hblock
      _ = _ := (sum_biUnion (shiftBlocks_pairwiseDisjoint I B hb)).symm
  have hncount : n + 1 ≤ 4 * I.card := by
    simp only [I, Nat.card_Ioc]
    omega
  have hlogp : Real.log (p : ℝ) ≤ 4 * (I.card : ℝ) * Real.log 4 := by
    have hceil : (p : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) p).le
    calc
      _ ≤ Real.log ((4 : ℝ) ^ (n + 1)) := Real.log_le_log hpR hceil
      _ = ((n + 1 : ℕ) : ℝ) * Real.log 4 := Real.log_pow _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hncount) hlog4.le
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hbig := (div_lt_iff₀ hlp).mp hdense
  have hupper := mul_le_mul_of_nonneg_left hlogp (show 0 ≤ (E.card : ℝ) by positivity)
  have hsmall := hlower.trans_lt hmass
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity : 0 < 20 * Real.log 4)] at hsmall
  linarith only [hsmall, hbig, hupper]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1
