import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H1_R1

/-! The diameter graph of a finite planar set has at most as many edges as vertices. -/

open scoped Classical
open EuclideanGeometry OMA.R_Erdos1082_erdos_1082_parts_i_R1

private lemma elimFirst {a b c d e f x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : y*a + z*b = 0) (i : x*c + z*d = 0) (j : x*e + y*f = 0) : x = 0 := by
  apply (mul_eq_zero.mp (show (b*f*c + a*d*e)*x = 0 from ?_)).resolve_left
    (by positivity)
  linear_combination -d*f*h + b*f*i + a*d*j

private lemma planeBound (S : Finset ℝ²) (p : ℝ²)
    (sep : ∀ a ∈ S, ∃ u : ℝ², inner ℝ u (a-p) = 0 ∧
      ∀ b ∈ S, a ≠ b → 0 < inner ℝ u (b-p)) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp h
  obtain ⟨u,hu,U⟩ := sep a ha
  obtain ⟨v,hv,V⟩ := sep b hb
  obtain ⟨w,hw,W⟩ := sep c hc
  have hn : ¬ LinearIndependent ℝ ![a-p,b-p,c-p] := by
    intro hi
    have := hi.fintype_card_le_finrank
    simp [finrank_euclideanSpace] at this
  obtain ⟨g,hg,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hn
  simp [Fin.sum_univ_succ] at hg
  have H := congrArg (inner ℝ u) hg
  have I := congrArg (inner ℝ v) hg
  have J := congrArg (inner ℝ w) hg
  simp only [inner_add_right, real_inner_smul_right, hu, hv, hw, mul_zero,
    zero_add, add_zero, inner_zero_right] at H I J
  apply hk
  fin_cases k
  · exact elimFirst (U b hb ab) (U c hc ac) (V a ha ab.symm) (V c hc bc)
      (W a ha ac.symm) (W b hb bc.symm) H I J
  · exact elimFirst (V a ha ab.symm) (V c hc bc) (U b hb ab) (U c hc ac)
      (W b hb bc.symm) (W a ha ac.symm) I H (by rw [add_comm]; exact J)
  · exact elimFirst (W a ha ac.symm) (W b hb bc.symm) (U c hc ac) (U b hb ab)
      (V c hc bc) (V a ha ab.symm) J (by rw [add_comm]; exact H) (by rw [add_comm]; exact I)

private lemma dotFormula (x y p : ℝ²) :
    dist x y ^ 2 = dist x p ^ 2 - 2 * inner ℝ (x-p) (y-p) + dist y p ^ 2 := by
  simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using norm_sub_sq_real (x-p) (y-p)

private lemma separator (p a q : ℝ²) (M : ℝ) (_hm : 0 < M)
    (ha : dist a p = M) (hq : dist q a = M) (hne : q ≠ p) :
    ∃ u : ℝ², inner ℝ u (a-p) = 0 ∧
      ∀ b : ℝ², dist b p = M → dist q b ≤ M → a ≠ b → 0 < inner ℝ u (b-p) := by
  refine ⟨(2*M^2) • (q-p) - (dist q p ^ 2) • (a-p), ?_, ?_⟩
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← dist_eq_norm, ha]
    have h := dotFormula q a p
    rw [hq, ha] at h
    linear_combination M^2 * h
  intro b hb hqb hab
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have h := dotFormula q b p
  rw [hb] at h
  have i := dotFormula a b p
  rw [ha,hb] at i
  have h₁ : dist q p ^ 2 ≤ 2 * inner ℝ (q-p) (b-p) := by
    linarith [pow_le_pow_left₀ dist_nonneg hqb 2]
  have h₂ : inner ℝ (a-p) (b-p) < M^2 := by
    linarith [pow_pos (dist_pos.mpr hab) 2]
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg M),
    mul_lt_mul_of_pos_left h₂ (pow_pos (dist_pos.mpr hne) 2)]

theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H1_R1.H1 := by
  intro A M hm hmax
  have pos : 0 < M := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hm
    exact dist_pos.mpr (Finset.mem_offDiag.mp h).2.2
  have bound (x : ℝ²) (hx : x ∈ A) (y : ℝ²) (hy : y ∈ A) : dist x y ≤ M := by
    by_cases h : x = y
    · simpa [h] using pos.le
    exact hmax _ (dist_mem hx hy h)
  let N (S : Finset ℝ²) (p : ℝ²) := S.filter fun x => dist x p = M
  let E (S T : Finset ℝ²) := ∑ p ∈ S, (N T p).card
  let P (p : ℝ²) := 1 < (N A p).card
  let B := A.filter P
  let L := A.filter fun x => ¬ P x
  have symm (S T : Finset ℝ²) : E S T = E T S := by
    have count (U : Finset ℝ²) (p : ℝ²) : (N U p).card = ∑ x ∈ U, if dist x p = M then 1 else 0 := by simp [N, Finset.sum_boole]
    simp only [E, count]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [dist_comm x]
  have split (T : Finset ℝ²) : E B T + E L T = E A T :=
    Finset.sum_filter_add_sum_filter_not A P _
  have low : E L A ≤ L.card := by
    simpa using Finset.sum_le_card_nsmul L (fun p => (N A p).card) 1
      (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
  have cross : E L B ≤ E L A := by
    apply Finset.sum_le_sum
    intro p _
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have high : E B B ≤ 2 * B.card := by
    rw [mul_comm]
    apply le_trans (Finset.sum_le_card_nsmul B (fun p => (N B p).card) 2 ?_) (by simp)
    intro p _
    apply planeBound _ p
    intro a ha
    obtain ⟨ha,hap⟩ := Finset.mem_filter.mp ha
    have hd : 1 < (N A a).card := (Finset.mem_filter.mp ha).2
    obtain ⟨q,hq,hne⟩ := Finset.exists_mem_ne hd p
    obtain ⟨hq,hqa⟩ := Finset.mem_filter.mp hq
    obtain ⟨u,hu,H⟩ := separator p a q M pos hap hqa hne
    refine ⟨u,hu,?_⟩
    intro b hb hab
    obtain ⟨hb,hbp⟩ := Finset.mem_filter.mp hb
    exact H b hbp (bound q hq b (Finset.mem_filter.mp hb).1) hab
  have eq : (∑ p ∈ A, ((A.erase p).filter fun x => dist p x = M).card) = E A A := by
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    ext x
    simp only [N, Finset.mem_filter, Finset.mem_erase, dist_comm p x]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨dist_pos.mp (h.2.symm ▸ pos),h.1⟩,h.2⟩⟩
  rw [eq, ← split A, symm B A, ← split B]
  have cards : B.card + L.card = A.card := Finset.card_filter_add_card_filter_not P
  omega
