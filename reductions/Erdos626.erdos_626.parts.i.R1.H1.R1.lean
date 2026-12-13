import OMAReductions.R_Erdos626_erdos_626_parts_i_R1

/-!
# An alteration criterion for dyadic girth growth

Compare the expected cost of breaking short cycles with a lower bound on
the expected number of edges that must be removed to save one color.
The candidates can have short cycles, and the two costs can be estimated
separately. A finite uniform sample allows repetitions.
-/

open SimpleGraph Erdos626
open scoped Classical

namespace OMA.R_Erdos626_erdos_626_parts_i_R1_H1_R1

/-- The first moment inequality. The bound b can be zero on poor samples. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ C : ℕ, ∀ i j : ℕ,
  C < g k (2^i) + g k (2^j) →
  let n := 2^(i+j)
  let t := g k (2^i) + g k (2^j) - C
  ∃ (r : ℕ) (G : Fin r → SimpleGraph (Fin n))
    (F : Fin r → Finset (Finset (Sym2 (Fin n)))) (b : Fin r → ℕ),
    (∀ x, (G x).Colorable k ∧ ((∀ A ∈ F x, A.Nonempty) ∧
      ∀ D : SimpleGraph (Fin n), D ≤ G x → D.egirth ≤ (t : ℕ∞) →
        ∃ A ∈ F x, A ⊆ D.edgeFinset) ∧
      ∀ S : Finset (Sym2 (Fin n)), ((G x).deleteEdges S).Colorable (k-1) →
        b x ≤ S.card) ∧
    (∑ x, (F x).card) < ∑ x, b x

/-- Deterministic alteration costs at most one deletion per pattern. -/
def H2 : Prop := ∀ (n t : ℕ) (G : SimpleGraph (Fin n))
    (F : Finset (Finset (Sym2 (Fin n)))),
    ((∀ A ∈ F, A.Nonempty) ∧
      ∀ D : SimpleGraph (Fin n), D ≤ G → D.egirth ≤ (t : ℕ∞) →
        ∃ A ∈ F, A ⊆ D.edgeFinset) →
    ∃ S : Finset (Sym2 (Fin n)), S.card ≤ F.card ∧
      (t : ℕ∞) < (G.deleteEdges S).egirth

lemma alteration : H2 := by
  intro n t G F h
  let pick (A : ↥F) := (h.1 A.val A.property).choose
  refine ⟨F.attach.image pick, Finset.card_image_le.trans (by simp), ?_⟩
  apply lt_of_not_ge
  intro he
  obtain ⟨A, ha, hs⟩ := h.2 _ (G.deleteEdges_le _) he
  rw [edgeFinset_deleteEdges] at hs
  have hm : pick ⟨A, ha⟩ ∈ A := (h.1 A ha).choose_spec
  exact (Finset.mem_sdiff.mp (hs hm)).2 (Finset.mem_image_of_mem pick (by simp))

private lemma bounded_thresholds (k n : ℕ) (hk : 3 ≤ k) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth} := by
  refine ⟨n, ?_⟩
  rintro m ⟨G,hG,hm⟩
  have hcyc : ¬ G.IsAcyclic := by
    intro hA
    have hc := hA.colorable_two.chromaticNumber_le
    rw [hG] at hc
    have : k ≤ 2 := by exact_mod_cast hc
    omega
  obtain ⟨a,w,hw,he⟩ := exists_egirth_eq_length.mpr hcyc
  have hl := hw.three_le_length
  obtain ⟨c⟩ := (cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a,w,hw,rfl⟩
  have hc : w.length ≤ n := by simpa using Fintype.card_le_of_injective _ c.injective
  rw [he] at hm
  have : m < w.length := by exact_mod_cast hm
  omega

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_parts_i_R1.H1 := by
  intro samples clean k hk
  obtain ⟨C, hc⟩ := samples k hk
  refine ⟨C, fun i j => ?_⟩
  by_cases h : C < g k (2^i) + g k (2^j)
  · obtain ⟨r,G,F,b,hs,ht⟩ := hc i j h
    obtain ⟨x,hx⟩ : ∃ x, (F x).card < b x := by
      by_contra! hn
      exact (not_le.mpr ht) (Finset.sum_le_sum fun x _ => hn x)
    obtain ⟨col,cov,cost⟩ := hs x
    obtain ⟨S,hsz,hg⟩ := clean _ _ _ _ cov
    have eq : (G x |>.deleteEdges S).chromaticNumber = k := by
      have e : k - 1 + 1 = k := by omega
      conv_rhs => rw [← e, Nat.cast_add_one]
      apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
      refine ⟨?_, fun he => (not_le.mpr hx) ((cost S he).trans hsz)⟩
      rw [e]
      exact Colorable.mono_left ((G x).deleteEdges_le _) col
    apply Nat.sub_le_iff_le_add.mp
    exact le_csSup (bounded_thresholds k _ (by omega)) ⟨_,eq,hg⟩
  · omega

end OMA.R_Erdos626_erdos_626_parts_i_R1_H1_R1
