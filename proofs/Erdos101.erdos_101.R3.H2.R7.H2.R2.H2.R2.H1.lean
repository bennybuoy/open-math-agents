import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2.H1 := by
  classical
  intro B W a b priv
  let point (x y : ℝ²) := ∑ p ∈ W.filter (fun p => p ∈ line[ℝ,x,y]), p
  have orient (p : ℝ²) (hp : p ∈ W) (x : ℝ²) (hx : x ∈ ({a p,b p} : Finset ℝ²)) :
      x ∈ B ∧ ∃ y ∈ B, point x y = p := by
    obtain ⟨ha,hb,_,hf⟩ := priv p hp
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨ha,b p,hb,by simp [point,hf]⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      refine ⟨hb,a p,ha,?_⟩
      simp [point, Set.pair_comm (b p) (a p), hf]
  let triples := B ×ˢ (B ×ˢ B)
  let decode (v : ℝ² × ℝ² × ℝ²) := line[ℝ,point v.1 v.2.1,point v.1 v.2.2]
  apply le_trans (Finset.card_le_card (t := triples.image decode) ?_)
  · exact le_trans Finset.card_image_le (by simp [triples, pow_succ, Nat.mul_assoc])
  intro L hL
  obtain ⟨hL, p,hp,q,hq,hne,hpL,hqL,hover⟩ := Finset.mem_filter.mp hL
  obtain ⟨x,hxp,hxq⟩ := Finset.not_disjoint_iff.mp hover
  obtain ⟨hx,y,hy,hyp⟩ := orient p hp x hxp
  obtain ⟨_,z,hz,hzq⟩ := orient q hq x hxq
  refine Finset.mem_image.mpr ⟨(x,y,z), Finset.mem_product.mpr
    ⟨hx,Finset.mem_product.mpr ⟨hy,hz⟩⟩, ?_⟩
  change line[ℝ,point x y,point x z] = L
  rw [hyp,hzq]
  obtain ⟨⟨u,_,v,_,_,rfl⟩,_⟩ := (four_lines_finite W).mem_toFinset.mp hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
