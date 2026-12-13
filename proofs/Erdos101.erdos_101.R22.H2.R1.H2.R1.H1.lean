import OMAReductions.R_Erdos101_erdos_101_R22_H2_R1_H2_R1

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R1_H2_R1.H1 := by
  intro ε hε
  let d := triangleRemovalBound (ε / 9)
  have hd : 0 < d := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
  refine ⟨d, hd, N, ?_⟩
  intro α β _ S B F hn hf hl he
  have pick (i : B) : ∃ x y z : S, x.val ∈ F i ∧ y.val ∈ F i ∧ z.val ∈ F i ∧
      x.val ≠ y.val ∧ x.val ≠ z.val ∧ y.val ≠ z.val := by
    obtain ⟨hs, hc⟩ := hf i i.property
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ :=
      two_lt_card_iff.mp (show 2 < (F i).card by omega)
    exact ⟨⟨x, hs hx⟩, ⟨y, hs hy⟩, ⟨z, hs hz⟩, hx, hy, hz, hxy, hxz, hyz⟩
  choose a b c ha hb hc hab hac hbc using pick
  have uniq (i j : B) (x y : S) (hne : x.val ≠ y.val)
      (hx : x.val ∈ F i) (hy : y.val ∈ F i) (hx' : x.val ∈ F j) (hy' : y.val ∈ F j) :
      i = j := Subtype.ext (hl i i.property j j.property _ _ hne hx hy hx' hy')
  have ab (i j : B) (e : a i = a j) (f : b i = b j) : i = j :=
    uniq i j _ _ (hab i) (ha i) (hb i) (e.symm ▸ ha j) (f.symm ▸ hb j)
  have ac (i j : B) (e : a i = a j) (f : c i = c j) : i = j :=
    uniq i j _ _ (hac i) (ha i) (hc i) (e.symm ▸ ha j) (f.symm ▸ hc j)
  have bc (i j : B) (e : b i = b j) (f : c i = c j) : i = j :=
    uniq i j _ _ (hbc i) (hb i) (hc i) (e.symm ▸ hb j) (f.symm ▸ hc j)
  let T := univ.image (fun i : B => (a i, b i, c i))
  have mt (x y z : S) : (x,y,z) ∈ T ↔ ∃ i : B, a i = x ∧ b i = y ∧ c i = z := by
    simp [T]
  haveI : ExplicitDisjoint T := by
    constructor <;> intro x y z w h g <;>
      obtain ⟨i, rfl, rfl, rfl⟩ := (mt _ _ _).mp h <;>
      obtain ⟨j, e, f, l⟩ := (mt _ _ _).mp g
    · exact (congrArg a (bc j i f l)).symm.trans e
    · exact (congrArg b (ac j i e l)).symm.trans f
    · exact (congrArg c (ab j i e f)).symm.trans l
  have ct : T.card = B.card := by
    unfold T
    rw [card_image_of_injective, card_univ, Fintype.card_coe]
    intro i j h
    exact ab i j (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h)
  have small : B.card ≤ S.card ^ 2 := by
    have h := Fintype.card_le_of_injective (fun i : B => (a i, b i))
      (fun i j e => ab i j (congrArg Prod.fst e) (congrArg Prod.snd e))
    simpa [sq] using h
  have far : (graph T).FarFromTriangleFree (ε / 9) := by
    apply TripartiteFromTriangles.farFromTriangleFree
    rw [ct, Fintype.card_coe]
    push_cast
    linarith
  have many := far.le_card_cliqueFinset
  simp only [Fintype.card_sum, Fintype.card_coe] at many
  push_cast at many
  let U := (univ : Finset (S × S × S)).filter fun t =>
    ∃ i j k : B, a i = t.1 ∧ b i = t.2.1 ∧ b j = t.2.1 ∧ c j = t.2.2 ∧
      a k = t.1 ∧ c k = t.2.2 ∧ t.2.2.val ∉ F i
  have cover : (graph T).cliqueFinset 3 ⊆ (T ∪ U).map toTriangle := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨p,q,r,eq,hpq,hpr,hqr⟩ := graph_triple hxy hxz hyz
    refine mem_map.mpr ⟨(p,q,r), ?_, eq⟩
    obtain ⟨_, h⟩ := Graph.in₀₁_iff.mp hpq
    obtain ⟨i,rfl,rfl,_⟩ := (mt _ _ _).mp h
    obtain ⟨_, g⟩ := Graph.in₁₂_iff.mp hqr
    obtain ⟨j,_,ej,rfl⟩ := (mt _ _ _).mp g
    obtain ⟨_, l⟩ := Graph.in₀₂_iff.mp hpr
    obtain ⟨k,ek,_,fk⟩ := (mt _ _ _).mp l
    by_cases hmem : (c j).val ∈ F i
    · have ji := uniq j i _ _ (hbc j) (hb j) (hc j) (ej.symm ▸ hb i) hmem
      subst j
      exact mem_union_left _ ((mt _ _ _).mpr ⟨i,rfl,rfl,rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i,j,k,rfl,rfl,ej,rfl,ek,fk,hmem⟩)
  have upper := (card_le_card cover).trans ((card_map _).trans_le (card_union_le T U))
  rw [ct] at upper
  have cost : (S.card : ℝ) ^ 2 ≤ d * (S.card : ℝ) ^ 3 := by
    have h := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
    nlinarith only [mul_le_mul_of_nonneg_right h.le (sq_nonneg (S.card : ℝ))]
  have lower : d * (S.card : ℝ) ^ 3 ≤ (U.card : ℝ) := by
    have hu : (((graph T).cliqueFinset 3).card : ℝ) ≤ B.card + (U.card : ℝ) := by
      exact_mod_cast upper
    have hs : (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast small
    unfold d at *
    linarith only [many, hu, hs, cost, sq_nonneg (S.card : ℝ)]
  refine lower.trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun t : S × S × S => (t.1.val, t.2.1.val, t.2.2.val)) ?_ ?_))
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨_,i,j,k,ex,ey,fy,fz,gx,gz,hz⟩ := mem_filter.mp ht
    change a i = x at ex
    change b i = y at ey
    change c j = z at fz
    subst x y z
    change b j = b i at fy
    change a k = a i at gx
    change c k = c j at gz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(a i).property,
      mem_product.mpr ⟨(b i).property, (c j).property⟩⟩, hab i, fy ▸ hbc j,
      gx ▸ gz ▸ (hac k).symm, ⟨i,i.property,ha i,hb i,hz⟩,
      ⟨j,j.property,fy ▸ hb j,hc j⟩, ⟨k,k.property,gz ▸ hc k,gx ▸ ha k⟩⟩
  · rintro ⟨x,y,z⟩ _ ⟨p,q,r⟩ _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.ext
      (Subtype.ext (congrArg (fun t => t.2.1) e)) (Subtype.ext (congrArg (fun t => t.2.2) e)))
