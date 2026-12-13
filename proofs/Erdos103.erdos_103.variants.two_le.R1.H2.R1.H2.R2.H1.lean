import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1_H2_R2

open Finset Erdos103
open scoped Classical

private theorem positive_normal {I : Type} [Fintype I] (S : Submodule ℝ (I → ℝ))
    (h : ∀ x ∈ S, (∀ i, 0 ≤ x i) → x = 0) :
    ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ ∀ x ∈ S, ∑ i, c i * x i = 0 := by
  have hd : Disjoint (S : Set (I → ℝ)) (stdSimplex ℝ I) := by
    refine Set.disjoint_left.mpr fun x hx hs => ?_
    have he := hs.2
    simp [h x hx hs.1] at he
  obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_closed_compact
    S.convex S.closed_of_finiteDimensional (convex_stdSimplex ℝ I)
    (isCompact_stdSimplex ℝ I) hd
  refine ⟨fun i => f (Pi.single i 1), fun i => ?_, fun x hx => ?_⟩
  · have hz := ha 0 S.zero_mem
    rw [map_zero] at hz
    exact hz.trans (hab.trans (hb _ (single_mem_stdSimplex ℝ i)))
  · have he : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hz : f x = 0 := by
      by_contra hn
      have ht := ha _ (S.smul_mem (a / f x) hx)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at ht
      exact lt_irrefl _ ht
    rw [he, map_sum] at hz
    simpa only [map_smul, smul_eq_mul, mul_comm] using hz

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R1_H2_R2.H1 := by
  intro A rigid p hp q hq u
  let E := (A ×ˢ A).filter fun e => dist e.1 e.2 = 1
  let T (v : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) := ∀ x ∈ A, ∀ y ∈ A,
    dist x y = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) → v x = v y
  let F (v : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) : Option ↥E → ℝ
    | none => -inner ℝ u (v p - v q)
    | some e => inner ℝ (v e.val.1 - v e.val.2) (e.val.1 - e.val.2)
  let S : Submodule ℝ (Option ↥E → ℝ) :=
    { carrier := {z | ∃ v, T v ∧ F v = z}
      zero_mem' := by
        refine ⟨0, fun _ _ _ _ _ => rfl, ?_⟩
        ext i
        cases i <;> simp [F]
      add_mem' := by
        rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
        refine ⟨v + w, fun x hx y hy d => congrArg₂ (· + ·) (hv x hx y hy d) (hw x hx y hy d), ?_⟩
        ext i
        cases i <;> simp [F, add_sub_add_comm, inner_add_left, inner_add_right] <;> abel
      smul_mem' := by
        rintro t _ ⟨v,hv,rfl⟩
        refine ⟨t • v, fun x hx y hy d => congrArg (t • ·) (hv x hx y hy d), ?_⟩
        ext i
        cases i <;> simp [F, ← smul_sub, real_inner_smul_left, inner_smul_right] }
  have hS : ∀ z ∈ S, (∀ i, 0 ≤ z i) → z = 0 := by
    rintro _ ⟨v,hv,rfl⟩ hn
    have hc := rigid v hv (fun x hx y hy d =>
      hn (some ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, d⟩⟩))
    ext i
    cases i with
    | none => simp [F, hc p hp q hq]
    | some e =>
      have he := mem_product.mp (mem_filter.mp e.property).1
      simp [F, hc _ he.1 _ he.2]
  obtain ⟨c, pos, hz⟩ := positive_normal S hS
  refine ⟨fun e => if h : e ∈ E then c (some ⟨e,h⟩) / c none else 0, ?_, ?_⟩
  · intro e he
    change e ∈ E at he
    simp only [dif_pos he]
    exact (div_pos (pos _) (pos _)).le
  intro v hv
  have h := hz (F v) ⟨v,hv,rfl⟩
  rw [Fintype.sum_option] at h
  rw [← E.sum_attach]
  simp only [Finset.attach_eq_univ, dif_pos (Subtype.property _), div_mul_eq_mul_div,
    ← Finset.sum_div]
  apply (eq_div_iff (pos none).ne').mpr
  simp only [F, mul_neg] at h
  linarith
