import OMAReductions.R_Erdos626_erdos_626_parts_ii_R2_H1_R1

/-! Short odd walks, independent sets from walk layers, and greedy coloring. -/
open SimpleGraph Filter
namespace OddBound
variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem shorter {a : Fin n} (p : G.Walk a a) (ho : p.length % 2 = 1) :
    G.egirth ≤ p.length := by
  induction L : p.length using Nat.strong_induction_on generalizing a with
  | h l ih =>
    cases p with
    | nil => simp at ho
    | @cons x y z e q =>
      rw [Walk.length_cons] at L ho
      have pos : 0 < q.length := by
        cases q with
        | nil => exact (e.ne rfl).elim
        | cons => simp
      by_cases hp : q.IsPath
      · rw [← L, ← Walk.length_cons e]
        apply egirth_le_length
        rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.tail_cons, Walk.length_cons]
        exact ⟨by simpa using hp, by omega⟩
      rw [← Walk.IsPath.getVert_injOn_iff, Set.InjOn] at hp
      push Not at hp
      obtain ⟨i, hi, j, hj, he, hn⟩ := hp
      change i ≤ q.length at hi
      change j ≤ q.length at hj
      wlog hij : i < j generalizing i j
      · apply this j i <;> first | assumption | exact he.symm | exact hn.symm | omega
      let r := ((q.drop i).take (j-i)).copy rfl (by
        rw [Walk.drop_getVert, Nat.add_sub_of_le hij.le, he] : _ = q.getVert i)
      let s := Walk.cons e ((q.take i).append ((q.drop j).copy he.symm rfl))
      have hr : r.length = j-i := by
        simp only [r, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      have hs : s.length = i + (q.length-j) + 1 := by
        simp only [s, Walk.length_cons, Walk.length_append, Walk.length_copy,
          Walk.take_length, Walk.drop_length]
        omega
      by_cases odd : r.length % 2 = 1
      · exact (ih r.length (by omega) r odd rfl).trans (by exact_mod_cast (show r.length ≤ l by omega))
      exact (ih s.length (by omega) s (by omega) rfl).trans (by exact_mod_cast (show s.length ≤ l by omega))

private def Free (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

private theorem block {k : ℕ} (hg : ((↑(2*k+1 : ℕ) : ℕ∞)) < G.egirth)
    (t : ℝ) (ht : 1 ≤ t) (hn : (n : ℝ) ≤ t^(k+1))
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ I B : Finset (Fin n), I ⊆ B ∧ B ⊆ S ∧ B.Nonempty ∧ Free G I ∧
      (∀ x ∈ I, ∀ y ∈ S, G.Adj x y → y ∈ B) ∧
      (B.card : ℝ) ≤ (2*t)*I.card := by
  classical
  obtain ⟨a, ha⟩ := hS
  let A := fun i : ℕ => S.filter fun x => ∃ p : G.Walk a x, p.length = i
  have step : ∃ i ≤ k, 0 < (A i).card ∧ ((A (i+1)).card : ℝ) ≤ t*(A i).card := by
    by_contra! bad
    have growth (i : ℕ) (hi : i ≤ k+1) : t^i ≤ ((A i).card : ℝ) := by
      induction i with
      | zero =>
        rw [pow_zero]
        exact_mod_cast Finset.card_pos.mpr (show (A 0).Nonempty from
          ⟨a, Finset.mem_filter.mpr ⟨ha, .nil, rfl⟩⟩)
      | succ i ih =>
        specialize ih (by omega)
        have h : 0 < ((A i).card : ℝ) := lt_of_lt_of_le (by positivity) ih
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
          (bad i (by omega) (by exact_mod_cast h)).le
    have h := growth k (by omega)
    have hp : 0 < ((A k).card : ℝ) := lt_of_lt_of_le (by positivity) h
    have cap : ((A (k+1)).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ (A (k+1))).trans_eq (Fintype.card_fin n)
    rw [pow_succ'] at hn
    exact (bad k le_rfl (by exact_mod_cast hp)).not_ge
      (cap.trans (hn.trans (mul_le_mul_of_nonneg_left h (by linarith))))
  obtain ⟨i, hi, hp, hb⟩ := step
  refine ⟨A i, A i ∪ A (i+1), Finset.subset_union_left,
    Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..),
    (Finset.card_pos.mp hp).mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨_, p, h⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, q, h'⟩ := Finset.mem_filter.mp hy
    let w := p.append (.cons e q.reverse)
    have hw : w.length = i + (i+1) := by simp [w, h, h']
    apply hg.not_ge
    refine (shorter w (by omega)).trans ?_
    exact_mod_cast (show w.length ≤ 2*k+1 by omega)
  · intro x hx y hy e
    obtain ⟨_, p, h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, p.concat e, by simp [h]⟩)
  · have hu := Finset.card_union_le (A i) (A (i+1))
    apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hu)
    rw [Nat.cast_add]
    nlinarith

private theorem large {k : ℕ} (hg : (↑(2*k+1 : ℕ) : ℕ∞) < G.egirth)
    (t : ℝ) (ht : 1 ≤ t) (hn : (n : ℝ) ≤ t^(k+1))
    (S : Finset (Fin n)) :
    ∃ I ⊆ S, Free G I ∧ (S.card : ℝ) ≤ (2*t)*I.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨I,B,hi,hb,hp,hf,he,hc⟩ := block hg t ht hn S h
      obtain ⟨J,hj,hg',hd⟩ := ih (S \ B) (Finset.sdiff_ssubset hb hp)
      have dis : Disjoint I J := Finset.disjoint_left.mpr fun x hx hy =>
        (Finset.mem_sdiff.mp (hj hy)).2 (hi hx)
      have cross : ∀ x ∈ I, ∀ y ∈ J, ¬ G.Adj x y := by
        intro x hx y hy e
        obtain ⟨hs,hn'⟩ := Finset.mem_sdiff.mp (hj hy)
        exact hn' (he x hx y hs e)
      refine ⟨I ∪ J, Finset.union_subset (hi.trans hb)
        (hj.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro x hx y hy e
        rcases Finset.mem_union.mp hx with hx|hx <;>
          rcases Finset.mem_union.mp hy with hy|hy
        · exact hf x hx y hy e
        · exact cross x hx y hy e
        · exact cross y hy x hx e.symm
        · exact hg' x hx y hy e
      · rw [Finset.card_union_of_disjoint dis, Nat.cast_add, mul_add]
        rw [Finset.card_sdiff_of_subset hb, Nat.cast_sub (Finset.card_le_card hb)] at hd
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, le_rfl, by simp [Free], by simp⟩

private theorem paint {k : ℕ} (hg : (↑(2*k+1 : ℕ) : ℕ∞) < G.egirth)
    (t : ℝ) (ht : 1 ≤ t) (hn : (n : ℝ) ≤ t^(k+1))
    (b : ℕ) (S : Finset (Fin n)) (hs : S.card < Real.exp (b/(2*t))) :
    ∃ f : Fin n → ℕ, (∀ x ∈ S, f x < b) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  classical
  induction b generalizing S with
  | zero =>
    simp only [Nat.cast_zero, zero_div, Real.exp_zero] at hs
    have e : S.card < 1 := by exact_mod_cast hs
    rw [Finset.card_eq_zero.mp (by omega : S.card = 0)]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨I, hi, hf, hc⟩ := large hg t ht hn S
    have hr : ((S \ I).card : ℝ) < Real.exp (b/(2*t)) := by
      rw [Finset.card_sdiff_of_subset hi, Nat.cast_sub (Finset.card_le_card hi)]
      have d : 0 < 2*t := by linarith
      have hdiv := (div_le_iff₀ d).mpr (by linarith : (S.card : ℝ) ≤ I.card * (2*t))
      calc
        _ ≤ (S.card : ℝ) * (-(1/(2*t)) + 1) := by
          rw [mul_add, mul_neg, ← mul_div_assoc, mul_one]
          linarith
        _ ≤ S.card * Real.exp (-(1/(2*t))) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
        _ < _ := by
          refine (mul_lt_mul_of_pos_right hs (Real.exp_pos (-(1/(2*t))))).trans_eq ?_
          rw [← Real.exp_add, Nat.cast_succ]
          congr 1
          ring
    obtain ⟨f, fb, fe⟩ := ih _ hr
    refine ⟨fun x => if x ∈ I then b else f x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · omega
      · exact Nat.lt_succ_of_lt (fb x (Finset.mem_sdiff.mpr ⟨hx, by assumption⟩))
    · intro x hx y hy e
      dsimp only
      split <;> rename_i h <;> split <;> rename_i h'
      · exact (hf x h y h' e).elim
      · exact (fb y (Finset.mem_sdiff.mpr ⟨hy,h'⟩)).ne'
      · exact (fb x (Finset.mem_sdiff.mpr ⟨hx,h⟩)).ne
      · exact fe x (Finset.mem_sdiff.mpr ⟨hx,h⟩) y (Finset.mem_sdiff.mpr ⟨hy,h'⟩) e

end OddBound

open OddBound

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R2_H1_R1.H1 := by
  intro m hm _ ε hε
  obtain ⟨k, rfl⟩ := hm
  let a : ℝ := 2 / ((↑(2*k+1 : ℕ) : ℝ) + 1)
  have ha : a * (↑(k+1 : ℕ) : ℝ) = 1 := by
    unfold a
    push_cast
    field_simp
    <;> ring
  have lim := (isLittleO_log_rpow_atTop hε).bound (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually lim,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))]
    with n hl hn
  intro G hg c hc
  have h1 : (1:ℝ) ≤ n := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  simp only [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.log n),
    abs_of_pos (Real.rpow_pos_of_pos hn0 ε)] at hl
  let t := (n : ℝ)^a
  have ht : 1 ≤ t := Real.one_le_rpow h1 (by unfold a; positivity)
  have eq : (n : ℝ) ≤ t^(k+1) := by
    unfold t
    rw [← Real.rpow_mul_natCast hn0.le, ha, Real.rpow_one]
  let b := ⌊(n : ℝ)^(a+ε)⌋₊
  have hb : (Finset.univ : Finset (Fin n)).card < Real.exp (b/(2*t)) := by
    rw [Finset.card_univ, Fintype.card_fin, ← Real.log_lt_iff_lt_exp hn0,
      lt_div_iff₀ (by linarith : 0 < 2*t)]
    have hf : (n : ℝ)^(a+ε) < b + (1:ℝ) := Nat.lt_floor_add_one _
    rw [Real.rpow_add hn0] at hf
    change t * (n : ℝ)^ε < _ at hf
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ t by linarith),
      one_le_mul_of_one_le_of_one_le ht hlog]
  obtain ⟨f, hf, he⟩ := paint hg t ht eq b _ hb
  have col : G.Colorable b :=
    ⟨Coloring.mk (fun x => ⟨f x, hf x (Finset.mem_univ _)⟩)
      (fun {x y} e h => he x (Finset.mem_univ _) y (Finset.mem_univ _) e (congrArg Fin.val h))⟩
  have le := col.chromaticNumber_le
  rw [hc] at le
  exact (Nat.cast_le.mpr (show c ≤ b by exact_mod_cast le)).trans (Nat.floor_le (by positivity))
