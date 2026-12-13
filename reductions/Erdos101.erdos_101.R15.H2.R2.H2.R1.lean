import OMAReductions.R_Erdos101_erdos_101_R15_H2_R2

/-!
# Ordered localization of four-point lines

H1 is an ordered linear hypergraph lemma. Partition the vertex order into k nearly
equal intervals. Each discarded edge uses a distinct within-interval pair, so the
loss is O(n²/k). Pigeonhole the surviving edges by their four interval indices.

H2 asks for sparsity of simultaneous secant extensions in four separated windows.
Only pairs from the first two windows are counted. The proof uses a generic shear
and injects the localized edges into this set of pairs.
-/

namespace OMA.R_Erdos101_erdos_101_R15_H2_R2_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R15_H2_R2
open scoped Classical Finset

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (x : ℝ² → ℝ) (E : Finset (AffineSubspace ℝ ℝ²))
      (F : AffineSubspace ℝ ℝ² → Finset ℝ²),
      N ≤ S.card → Set.InjOn x S →
      (∀ e ∈ E, F e ⊆ S ∧ (F e).card = 4) →
      (∀ e ∈ E, ∀ f ∈ E, ∀ a ∈ F e, ∀ b ∈ F e, a ≠ b → a ∈ F f → b ∈ F f → e = f) →
      δ * (S.card : ℝ)^2 ≤ E.card →
      ∃ (A B C D : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²)),
        A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧
        (∀ u ∈ A, ∀ v ∈ B, x u < x v) ∧ (∀ u ∈ B, ∀ v ∈ C, x u < x v) ∧ (∀ u ∈ C, ∀ v ∈ D, x u < x v) ∧ T ⊆ E ∧
        ε * (S.card : ℝ)^2 ≤ T.card ∧
        ∀ e ∈ T, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D,
          a ∈ F e ∧ b ∈ F e ∧ c ∈ F e ∧ d ∈ F e

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (S A B C D : Finset ℝ²) (t : ℝ),
    let proj := fun (r : ℝ) (p : ℝ²) => p 0 + r * p 1
    let slope := fun (r : ℝ) (a b : ℝ²) => (b 1 - a 1) / (proj r b - proj r a)
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Set.InjOn (proj t) S →
    A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S →
    (∀ u ∈ A, ∀ v ∈ B, (proj t) u < (proj t) v) → (∀ u ∈ B, ∀ v ∈ C, (proj t) u < (proj t) v) → (∀ u ∈ C, ∀ v ∈ D, (proj t) u < (proj t) v) →
    (((A ×ˢ B).filter fun z => ∃ c ∈ C, ∃ d ∈ D,
      slope t z.1 z.2 = slope t z.1 c ∧ slope t z.1 z.2 = slope t z.1 d).card : ℝ)
      < ε * (S.card : ℝ)^2

lemma shear (S : Finset ℝ²) : ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) S := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((S ×ˢ S).image
    (fun z => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)))
  refine ⟨t, ?_⟩
  intro a ha b hb he
  dsimp at he
  by_cases h : a 1 = b 1
  · rw [h] at he
    exact r2_ext (by linarith) h
  exfalso
  apply ht
  refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)

lemma secant {t : ℝ} {a b c : ℝ²} :
    let proj := fun (r : ℝ) (p : ℝ²) => p 0 + r * p 1
    let slope := fun (r : ℝ) (u v : ℝ²) => (v 1 - u 1) / (proj r v - proj r u)
    proj t a < proj t b → proj t a < proj t c → c ∈ line[ℝ, a, b] →
    slope t a b = slope t a c := by
  intro proj slope hb hc hm
  unfold slope
  apply (div_eq_div_iff (sub_pos.mpr hb).ne' (sub_pos.mpr hc).ne').mpr
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  unfold proj
  simp only [lineMap_coord]
  ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R15_H2_R2.H2 := by
  intro extract sparse δ hδ _
  obtain ⟨ε, he, N, splitE⟩ := extract (δ / 12) (by positivity)
  obtain ⟨M, bound⟩ := sparse ε he
  refine ⟨max N M, ?_⟩
  intro S _ _ _ E _ hn h5 lines _ dense _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨t, ht⟩ := shear S
  let proj := fun (r : ℝ) (p : ℝ²) => p 0 + r * p 1
  let F := fun e : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ e)
  have hl := fun e (h : e ∈ E) => (lines e).mp h
  have hu : ∀ e ∈ E, ∀ a ∈ F e, ∀ b ∈ F e, a ≠ b → line[ℝ,a,b] = e := by
    intro e h a ha b hb
    exact line_through (hl e h) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  obtain ⟨A,B,C,D,T,hA,hB,hC,hD,ab,bc,cd,sub,large,w⟩ :=
    splitE S (proj t) E F (le_of_max_le_left hn) ht
      (fun e h => ⟨Finset.filter_subset _ _, four_points (hl e h)⟩)
      (fun e h f k a ha b hb ne hfa hfb =>
        (hu e h a ha b hb ne).symm.trans (hu f k a hfa b hfb ne)) dense
  apply (not_lt_of_ge large)
  apply lt_of_le_of_lt _ (bound S A B C D t (le_of_max_le_right hn) h5 ht hA hB hC hD ab bc cd)
  choose! a ha b hb c hc d hd mem using w
  have eqn : ∀ e ∈ T, line[ℝ,a e,b e] = e := by
    intro e h
    exact hu e (sub h) _ (mem e h).1 _ (mem e h).2.1
      (ne_of_apply_ne (proj t) (ab _ (ha e h) _ (hb e h)).ne)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun e => (a e,b e))
  · intro e h
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha e h,hb e h⟩,
      c e,hc e h,d e,hd e h,?_⟩
    have x := ab _ (ha e h) _ (hb e h)
    have y := x.trans (bc _ (hb e h) _ (hc e h))
    have z := y.trans (cd _ (hc e h) _ (hd e h))
    exact ⟨secant (t := t) (a := a e) (b := b e) (c := c e) x y (by rw [eqn e h]; exact (Finset.mem_filter.mp (mem e h).2.2.1).2),
      secant (t := t) (a := a e) (b := b e) (c := d e) x z (by rw [eqn e h]; exact (Finset.mem_filter.mp (mem e h).2.2.2).2)⟩
  · intro e h f k heq
    obtain ⟨u,v⟩ := Prod.mk.inj heq
    exact (eqn e h).symm.trans (by rw [u,v,eqn f k])

end OMA.R_Erdos101_erdos_101_R15_H2_R2_H2_R1
