import OMAReductions.R_Erdos101_erdos_101_R1_H1_R9

namespace OMA.R_Erdos101_erdos_101_R1_H1_R9_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators

/-- Iterated averaging in a bipartite graph. Each step discards the already
chosen vertices and retains at least half the original density fraction. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ k : ℕ, ∃ N : ℕ,
    ∀ (S T : Finset ℝ²) (A : ℝ² → Finset ℝ²), N ≤ S.card →
      (∀ p ∈ T, A p ⊆ S ∧ δ * S.card ≤ (A p).card) →
      ∃ C U : Finset ℝ², C ⊆ S ∧ C.card = k ∧ U ⊆ T ∧
        (δ / 2) ^ k * T.card ≤ (U.card : ℝ) ∧ ∀ p ∈ U, C ⊆ A p

/-- The geometric obstruction only needs to treat a complete grid of
four-point joins. The number of centers may be chosen after the density,
and every row uses distinct lines. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 3 ≤ k ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S C U : Finset ℝ²), N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      C ⊆ S → C.card = k → U ⊆ S → (δ / 2) ^ k * δ * S.card ≤ (U.card : ℝ) →
      (∀ p ∈ U, (∀ q ∈ C, p ≠ q ∧ line[ℝ,p,q] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        Set.InjOn (fun q => line[ℝ,p,q]) (C : Set ℝ²) ∧
        ∃ D : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ (D.card : ℝ) ∧
          ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ)

theorem averaging : H1 := by
  intro δ hd k
  induction k with
  | zero =>
    refine ⟨0, fun S T A _ _ => ⟨∅, T, by simp, rfl, by simp, by simp, by simp⟩⟩
  | succ k ih =>
    obtain ⟨N, ih⟩ := ih
    obtain ⟨m, hm⟩ := exists_nat_gt ((k : ℝ) / (δ / 2))
    refine ⟨max N (max m (k+1)), ?_⟩
    intro S T A hn ha
    obtain ⟨hn, hm', hk'⟩ := (show N ≤ S.card ∧ m ≤ S.card ∧ k+1 ≤ S.card by omega)
    obtain ⟨C,U,hcs,hk,hu,hsize,hrow⟩ := ih S T A hn ha
    have hcost : (C.card : ℝ) < δ / 2 * S.card := by
      rw [hk, mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp
        (hm.trans_le (Nat.cast_le.mpr hm'))
    let V := S \ C
    have hv : V.Nonempty := by
      apply Finset.card_pos.mp
      unfold V
      rw [Finset.card_sdiff_of_subset hcs, hk]
      omega
    let W := fun q : ℝ² => U.filter (fun p => q ∈ A p)
    have lower : ∀ p ∈ U, δ / 2 * S.card ≤
        ((V.filter (fun q => q ∈ A p)).card : ℝ) := by
      intro p hp
      obtain ⟨hs,hl⟩ := ha p (hu hp)
      have heq : V.filter (fun q => q ∈ A p) = A p \ C := by
        ext q
        simp only [V, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
      rw [heq]
      have eq : (((A p \ C).card : ℝ) + C.card) = (A p).card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (hrow p hp)
      linarith
    have count : (∑ p ∈ U, (V.filter (fun q => q ∈ A p)).card) =
        ∑ q ∈ V, (W q).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p q => q ∈ A p)
    have good : ∃ q ∈ V, δ / 2 * U.card ≤ ((W q).card : ℝ) := by
      by_contra! bad
      have aux : (V.card : ℝ) ≤ S.card :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
      apply lt_irrefl ((V.card : ℝ) * (δ / 2 * U.card))
      calc
        _ ≤ (S.card : ℝ) * (δ / 2 * U.card) :=
          mul_le_mul_of_nonneg_right aux (by positivity)
        _ = ∑ _p ∈ U, δ / 2 * (S.card : ℝ) := by simp; ring
        _ ≤ ∑ p ∈ U, ((V.filter (fun q => q ∈ A p)).card : ℝ) := Finset.sum_le_sum lower
        _ = ∑ q ∈ V, ((W q).card : ℝ) := by exact_mod_cast count
        _ < ∑ _q ∈ V, δ / 2 * (U.card : ℝ) := Finset.sum_lt_sum_of_nonempty hv bad
        _ = _ := by simp
    obtain ⟨q,hq,hw⟩ := good
    obtain ⟨hs,hout⟩ := Finset.mem_sdiff.mp hq
    refine ⟨insert q C, W q, Finset.insert_subset hs hcs, by rw [Finset.card_insert_of_notMem hout,hk],
      (Finset.filter_subset _ U).trans hu, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize (by positivity)).trans hw
    · intro p hp
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
      exact Finset.insert_subset he (hrow p hp)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R9.H2 := by
  intro hav hgeom τ ht _
  let δ := 3 * τ ^ 2 / 128
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k, _, d, c, hc, N, hg⟩ := hgeom δ hd
  obtain ⟨M, ha⟩ := hav δ hd k
  refine ⟨d, c, hc, max M N, ?_⟩
  intro S T X Y B E hn hf hb _ hx hy _ he htxy hsize hdeg _ _ _ _ _ _ _
  have hts : T ⊆ S := htxy.trans (Finset.union_subset hx hy)
  have hfour : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L h => (hb L).mp (he h)
  let D := fun p : ℝ² => E.filter (fun L => p ∈ L)
  have pick : ∀ p : ℝ², ∀ L ∈ D p, ∃ q ∈ S, p ≠ q ∧ line[ℝ,p,q] = L := by
    intro p L hl
    obtain ⟨hel, hp⟩ := Finset.mem_filter.mp hl
    have h4 := hfour L hel
    have hpos : 0 < ((S.filter (fun q => q ∈ L)).erase p).card := by
      have h : (S.filter (fun q => q ∈ L)).card - 1 ≤ ((S.filter (fun q => q ∈ L)).erase p).card := Finset.pred_card_le_card_erase
      rw [OMA.R_Erdos101_erdos_101_R1.four_points h4] at h
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hs, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨q, hs, hne.symm, OMA.R_Erdos101_erdos_101_R1.line_through h4 hp hq hne.symm⟩
  choose! f hsub hne hline using pick
  let A := fun p => (D p).image (f p)
  have hA : ∀ p ∈ T, A p ⊆ S ∧ δ * S.card ≤ ((A p).card : ℝ) := by
    intro p hp
    constructor
    · intro q hq
      obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp hq
      exact hsub p L hl
    · have hinj : Set.InjOn (f p) (D p : Set (AffineSubspace ℝ ℝ²)) := by
        intro L hl J hj e
        rw [← hline p L hl, ← hline p J hj, e]
      unfold A
      rw [Finset.card_image_of_injOn hinj]
      exact (hdeg p hp).1
  obtain ⟨C,U,hcs,hk,hu,hus,hca⟩ := ha S T A (max_le_iff.mp hn).1 hA
  have hul : (δ / 2) ^ k * δ * S.card ≤ (U.card : ℝ) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsize (by positivity)).trans hus
  have grid := hg S C U (max_le_iff.mp hn).2 hf hcs hk (hu.trans hts) hul
  have rows : ∀ p ∈ U, (∀ q ∈ C, p ≠ q ∧ line[ℝ,p,q] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      Set.InjOn (fun q => line[ℝ,p,q]) (C : Set ℝ²) ∧
      ∃ Z : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ (Z.card : ℝ) ∧
        ∀ L ∈ Z, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    refine ⟨?_, ?_, D p, (hdeg p (hu hp)).1, ?_⟩
    · intro q hq
      obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp (hca p hp hq)
      rw [hline p L hl]
      exact ⟨hne p L hl, hfour L (Finset.mem_filter.mp hl).1⟩
    · intro q hq r hr e
      obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp (hca p hp hq)
      obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp (hca p hp hr)
      exact congrArg (f p) ((hline p L hl).symm.trans (e.trans (hline p J hj)))
    · intro L hl
      exact ⟨(Finset.mem_filter.mp hl).2, hfour L (Finset.mem_filter.mp hl).1⟩
  obtain ⟨F,hf0,hfd,hfc⟩ := grid rows
  exact ⟨F,hf0,hfd,hfc.trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset_filter _ hu)))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R9_H2_R1
