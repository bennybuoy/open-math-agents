import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H2_R1

/-! Successive monotone subsequences bound each prime exponent by an endpoint exponent. -/
open Finset

private lemma select_one (a b : ℕ) : ∃ N : ℕ, ∀ (f : ℕ → ℕ) (W : Finset ℕ),
    N < W.card →
    (∃ U ⊆ W, a ≤ U.card ∧ MonotoneOn f (U : Set ℕ)) ∨
    (∃ U ⊆ W, b ≤ U.card ∧ AntitoneOn f (U : Set ℕ)) := by
  classical
  induction a generalizing b with
  | zero =>
    exact ⟨0, fun _ _ _ => Or.inl ⟨∅, empty_subset _, by simp, fun _ hi => False.elim (notMem_empty _ hi)⟩⟩
  | succ a ia =>
    induction b with
    | zero =>
      exact ⟨0, fun _ _ _ => Or.inr ⟨∅, empty_subset _, by simp, fun _ hi => False.elim (notMem_empty _ hi)⟩⟩
    | succ b ib =>
      obtain ⟨A, hA⟩ := ia (b+1)
      obtain ⟨B, hB⟩ := ib
      refine ⟨A+B+1, ?_⟩
      intro f W hw
      have hn : W.Nonempty := card_pos.mp (by omega)
      let x := W.min' hn
      have hx : x ∈ W := min'_mem _ _
      let S := W.erase x
      let P := S.filter (fun i => f x ≤ f i)
      let Q := S \ P
      have hp (i) (hi : i ∈ P) : i ∈ W ∧ x < i ∧ f x ≤ f i := by
        obtain ⟨he, hf⟩ := mem_filter.mp hi
        obtain ⟨hne, hi⟩ := mem_erase.mp he
        exact ⟨hi, lt_of_le_of_ne (W.min'_le i hi) hne.symm, hf⟩
      have hq (i) (hi : i ∈ Q) : i ∈ W ∧ x < i ∧ f i ≤ f x := by
        obtain ⟨he, hnot⟩ := mem_sdiff.mp hi
        obtain ⟨hne, hi⟩ := mem_erase.mp he
        exact ⟨hi, lt_of_le_of_ne (W.min'_le i hi) hne.symm,
          le_of_not_ge (fun h => hnot (mem_filter.mpr ⟨he,h⟩))⟩
      by_cases h : A < P.card
      · rcases hA f P h with ⟨U,hU,hu,hm⟩ | ⟨U,hU,hu,hm⟩
        · left
          have hxu : x ∉ U := fun hx' => (hp _ (hU hx')).2.1.false
          refine ⟨insert x U, insert_subset hx (fun i hi => (hp i (hU hi)).1), by simpa [hxu] using hu, ?_⟩
          intro i hi j hj hij
          rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
          · rfl
          · exact (hp _ (hU hj)).2.2
          · exact False.elim ((hp _ (hU hi)).2.1.not_ge hij)
          · exact hm hi hj hij
        · exact Or.inr ⟨U, fun i hi => (hp i (hU hi)).1, hu, hm⟩
      · have hc := card_sdiff_add_card_eq_card (filter_subset (fun i => f x ≤ f i) S)
        change Q.card + P.card = S.card at hc
        have hs : S.card = W.card - 1 := card_erase_of_mem hx
        rcases hB f Q (by omega) with ⟨U,hU,hu,hm⟩ | ⟨U,hU,hu,hm⟩
        · exact Or.inl ⟨U, fun i hi => (hq i (hU hi)).1, hu, hm⟩
        · right
          have hxu : x ∉ U := fun hx' => (hq _ (hU hx')).2.1.false
          refine ⟨insert x U, insert_subset hx (fun i hi => (hq i (hU hi)).1), by simpa [hxu] using hu, ?_⟩
          intro i hi j hj hij
          rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
          · rfl
          · exact (hq _ (hU hj)).2.2
          · exact False.elim ((hq _ (hU hi)).2.1.not_ge hij)
          · exact hm hi hj hij

private lemma select_all (s k : ℕ) : ∃ N : ℕ, ∀ (f : ℕ → ℕ → ℕ) (T W : Finset ℕ),
    T.card ≤ s → N < W.card → ∃ U ⊆ W, k ≤ U.card ∧ ∀ q ∈ T,
      MonotoneOn (f q) (U : Set ℕ) ∨ AntitoneOn (f q) (U : Set ℕ) := by
  classical
  induction s generalizing k with
  | zero =>
    refine ⟨k, ?_⟩
    intro f T W ht hw
    have : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨W, Subset.rfl, hw.le, by simp [this]⟩
  | succ s ih =>
    obtain ⟨M, hM⟩ := select_one k k
    obtain ⟨N, hN⟩ := ih (M+1)
    refine ⟨N, ?_⟩
    intro f T W ht hw
    rcases T.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
    · obtain ⟨V,hV,hv,_⟩ := hN f ∅ W (by simp) hw
      rcases hM (f 0) V (by omega) with ⟨U,hU,hu,_⟩ | ⟨U,hU,hu,_⟩ <;>
        exact ⟨U,hU.trans hV,hu,by simp⟩
    · obtain ⟨V,hV,hv,hm⟩ := hN f (T.erase q) W (by rw [card_erase_of_mem hq]; omega) hw
      obtain ⟨U,hU,hu,ho⟩ : ∃ U ⊆ V, k ≤ U.card ∧
          (MonotoneOn (f q) (U : Set ℕ) ∨ AntitoneOn (f q) (U : Set ℕ)) := by
        rcases hM (f q) V (by omega) with ⟨U,hU,hu,h⟩ | ⟨U,hU,hu,h⟩
        · exact ⟨U,hU,hu,Or.inl h⟩
        · exact ⟨U,hU,hu,Or.inr h⟩
      refine ⟨U,hU.trans hV,hu,?_⟩
      intro r hr
      by_cases he : r = q
      · simpa [he] using ho
      · exact (hm r (mem_erase.mpr ⟨he,hr⟩)).imp (fun h => h.mono hU) (fun h => h.mono hU)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro s k
  obtain ⟨N,hN⟩ := select_all s (k+2)
  refine ⟨N, ?_⟩
  intro v T W hs hw hvals
  obtain ⟨V,hV,hc,hm⟩ := hN (fun q i => (v i).factorization q) T W hs hw
  have hn : V.Nonempty := card_pos.mp (by omega)
  let x := V.min' hn
  let z := V.max' hn
  have hx : x ∈ W := hV (min'_mem _ _)
  have hz : z ∈ W := hV (max'_mem _ _)
  let U := (V.erase x).erase z
  refine ⟨x,hx,z,hz,U,(erase_subset _ _).trans ((erase_subset _ _).trans hV), ?_, ?_⟩
  · have h₁ := pred_card_le_card_erase (s := V) (a := x)
    have h₂ := pred_card_le_card_erase (s := V.erase x) (a := z)
    dsimp [U]
    omega
  · intro p hp
    obtain ⟨hpz,hp⟩ := mem_erase.mp hp
    obtain ⟨hpx,hp⟩ := mem_erase.mp hp
    have hxp := V.min'_le p hp
    have hpz' := V.le_max' p hp
    refine ⟨lt_of_le_of_ne hxp hpx.symm, lt_of_le_of_ne hpz' hpz, ?_⟩
    have hxv := (hvals x hx).1
    have hzv := (hvals z hz).1
    apply (Nat.factorization_le_iff_dvd (hvals p (hV hp)).1 (Nat.lcm_ne_zero hxv hzv)).mp
    intro q
    rw [Nat.factorization_lcm hxv hzv]
    change (v p).factorization q ≤ max ((v x).factorization q) ((v z).factorization q)
    by_cases hq : q ∈ T
    · rcases hm q hq with h | h
      · exact le_max_of_le_right (h hp (max'_mem _ _) hpz')
      · exact le_max_of_le_left (h (min'_mem _ _) hp hxp)
    · have hq' : q ∉ (v p).primeFactors := fun h => hq ((hvals p (hV hp)).2 h)
      have hz' : (v p).factorization q = 0 := by
        simpa [← Nat.support_factorization] using hq'
      simp [hz']
