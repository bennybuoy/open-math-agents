import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1

open EuclideanGeometry
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1.H1 := by
  classical
  intro F q hq
  let P := F.biUnion fun L => Finset.univ.image (q L)
  let e (L : F) (i : Fin 4) : P :=
    ⟨q L i, Finset.mem_biUnion.mpr ⟨L, L.property, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩⟩
  have inj (L : F) : Function.Injective (e L) :=
    fun _ _ h => hq L L.property (congrArg Subtype.val h)
  let C := ↥P → Fin 4
  let good (c : C) := Finset.univ.filter fun L : F => ∀ i, c (e L i) = i
  let fix (L : F) (c : C) (p : P) : Fin 4 :=
    if h : ∃ i, e L i = p then h.choose else c p
  have fixed (L : F) (c : C) (i) : fix L c (e L i) = i := by
    unfold fix
    split
    next h => exact inj L h.choose_spec
    next h => exact False.elim (h ⟨i, rfl⟩)
  let pack (x : ↥F × C) : (Σ c : C, ↥(good c)) × (Fin 4 → Fin 4) :=
    (⟨fix x.1 x.2, ⟨x.1, Finset.mem_filter.mpr ⟨by simp, fixed _ _⟩⟩⟩, x.2 ∘ e x.1)
  have hpack : Function.Injective pack := by
    rintro ⟨L,c⟩ ⟨M,d⟩ h
    have hL : L = M := congrArg (fun z => z.1.2.val) h
    subst M
    have hf : fix L c = fix L d := congrArg (fun z => z.1.1) h
    have hr : c ∘ e L = d ∘ e L := congrArg Prod.snd h
    congr 1
    funext p
    by_cases hp : ∃ i, e L i = p
    · obtain ⟨i,rfl⟩ := hp
      exact congrFun hr i
    · simpa [fix, hp] using congrFun hf p
  have bound := Fintype.card_le_of_injective pack hpack
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin] at bound
  have ex : ∃ c : C, F.card ≤ 256 * (good c).card := by
    by_contra! hn
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := C))
      (fun c _ => hn c)
    rw [← Finset.mul_sum] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    change F.card * Fintype.card C ≤ (∑ c : C, (good c).card) * 256 at bound
    nlinarith
  obtain ⟨c,hc⟩ := ex
  let extend (p : ℝ²) := if h : p ∈ P then c ⟨p,h⟩ else 0
  refine ⟨extend, (good c).map (Function.Embedding.subtype _), ?_, by simpa using hc, ?_⟩
  · intro L h
    obtain ⟨M,_,rfl⟩ := Finset.mem_map.mp h
    exact M.property
  · intro L h i
    obtain ⟨M,hM,rfl⟩ := Finset.mem_map.mp h
    simpa [extend, (e M i).property, e] using (Finset.mem_filter.mp hM).2 i
