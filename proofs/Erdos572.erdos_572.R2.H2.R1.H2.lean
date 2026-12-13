import OMAReductions.R_Erdos572_erdos_572_R2_H2_R1

/-!
Choose two distinct edges in each unlabelled cycle copy and forbid keeping both.
A greedy selection leaves enough edges while breaking every copy. Padding the
result with isolated vertices preserves cycle-freeness.
-/
open SimpleGraph Finset

/-- Select a subset avoiding every indexed pair. The term `T.card` pays for
discarding elements that occur in at least `q` pairs. Otherwise we keep the
element and remove at most `q` elements including it and its partners. -/
private theorem selectEdges {α ι : Type} (a b : ι → α) (hne : ∀ i, a i ≠ b i)
    (q : ℕ) (S : Finset α) (T : Finset ι) :
    ∃ U ⊆ S, (∀ i ∈ T, a i ∈ U → b i ∉ U) ∧
      q * S.card ≤ q * q * U.card + T.card := by
  classical
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · subst S
      exact ⟨∅, by simp⟩
    let P := fun i => a i = x ∨ b i = x
    let D := T.filter P
    let R := T.filter (fun i => ¬ P i)
    have hcard : D.card + R.card = T.card := card_filter_add_card_filter_not P
    by_cases hd : q ≤ D.card
    · obtain ⟨U, hu, hf, hb⟩ := ih _ (erase_ssubset hx) R
      refine ⟨U, hu.trans (erase_subset _ _), ?_, ?_⟩
      · intro i hi ha hbi
        exact hf i (mem_filter.mpr ⟨hi, not_or.mpr
          ⟨(mem_erase.mp (hu ha)).1, (mem_erase.mp (hu hbi)).1⟩⟩) ha hbi
      · have he := card_erase_add_one hx
        rw [← he, mul_add, mul_one]
        omega
    · let f := fun i => if a i = x then b i else a i
      let L := insert x (D.image f)
      have hl : L.card ≤ q := (card_insert_le _ _).trans
        ((Nat.add_le_add_right card_image_le 1).trans (by omega))
      have hxL : x ∈ L := mem_insert_self _ _
      have hs : S \ L ⊂ S := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hxL⟩
      obtain ⟨U, hu, hf, hb⟩ := ih _ hs R
      have out : ∀ y ∈ U, y ∉ L := fun y hy => (mem_sdiff.mp (hu hy)).2
      refine ⟨insert x U, insert_subset hx (hu.trans sdiff_subset), ?_, ?_⟩
      · intro i hi ha hbi
        by_cases hp : P i
        · have hfL : f i ∈ L := mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨hi, hp⟩))
          have := hne i
          simp only [mem_insert] at ha hbi
          unfold f at hfL
          unfold P at hp
          split at hfL <;> grind
        · obtain ⟨ha', hb'⟩ := not_or.mp hp
          exact hf i (mem_filter.mpr ⟨hi, hp⟩) ((mem_insert.mp ha).resolve_left ha')
            ((mem_insert.mp hbi).resolve_left hb')
      · rw [card_insert_of_notMem (fun h => out x h hxL), mul_add, mul_one]
        have hle : S.card ≤ (S \ L).card + q := by
          have := card_sdiff_add_card_inter S L
          have := card_le_card (inter_subset_right (s₁ := S) (s₂ := L))
          omega
        have := Nat.mul_le_mul_left q hle
        rw [mul_add] at this
        omega

private theorem paddedBound {r m n : ℕ} (h : m ≤ n) (G : SimpleGraph (Fin m))
    (hf : (cycleGraph (r + 3)).Free G) :
    G.edgeSet.ncard ≤ extremalNumber n (cycleGraph (r + 3)) := by
  classical
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  have hp : (cycleGraph (r + 3)).Free (G.map f) := by
    rintro ⟨c⟩
    have pre (v : Fin (r + 3)) : ∃ x, f x = c v := by
      obtain ⟨w, hw⟩ := ((cycleGraph (r + 3)).degree_pos_iff_exists_adj v).mp
        (by rw [cycleGraph_degree_three_le]; decide)
      obtain ⟨x, _, _, hx, _⟩ := (map_adj f G _ _).mp (c.toHom.map_adj hw)
      exact ⟨x, hx⟩
    choose g hg using pre
    apply hf
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro u v huv
      apply (map_adj_apply (f := f)).mp
      rw [hg, hg]
      exact c.toHom.map_adj huv
    · intro u v huv
      apply c.injective
      exact (hg u).symm.trans ((congrArg f (show g u = g v from huv)).trans (hg v))
  have hh := card_edgeFinset_le_extremalNumber hp
  rw [Fintype.card_fin, ← card_edgeSet, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card',
    edgeSet_map f, Set.ncard_image_of_injective _ f.sym2Map.injective] at hh
  exact hh

private theorem estimate (B M U C : ℕ)
    (bound : (2 * B + 2) * M ≤ (2 * B + 2) * (2 * B + 2) * U + C)
    (hc : C ≤ B * M) : M ≤ (4 * B + 4) * U := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B + 1 by omega)
  nlinarith

private theorem cyclePair {V : Type} {G : SimpleGraph V} (r : ℕ) (K : G.Subgraph)
    (hK : Nonempty (cycleGraph (r + 3) ≃g K.coe)) :
    ∃ a b, a ∈ K.edgeSet ∧ b ∈ K.edgeSet ∧ a ≠ b := by
  let H := cycleGraph (r + 3)
  obtain ⟨e⟩ := hK
  have hd : 1 < (H.neighborFinset 0).card := by
    change 1 < (cycleGraph (r + 3)).degree 0
    rw [cycleGraph_degree_three_le]
    decide
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hd
  let f : Fin (r + 3) → V := fun x => (e x).val
  have inj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have mem (x : Fin (r + 3)) (hx : x ∈ H.neighborFinset 0) :
      s(f 0, f x) ∈ K.edgeSet := by
    rw [Subgraph.mem_edgeSet]
    exact e.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp hx)
  refine ⟨_, _, mem u hu, mem v hv, ?_⟩
  intro heq
  rcases Sym2.eq_iff.mp heq with h | h
  · exact huv (inj h.2)
  · exact huv (inj (h.2.trans h.1))

private theorem liftCopy {V W : Type} {F G : SimpleGraph V} (H : SimpleGraph W)
    (le : F ≤ G) (hc : H ⊑ F) :
    ∃ K : G.Subgraph, Nonempty (H ≃g K.coe) ∧ K.edgeSet ⊆ F.edgeSet := by
  obtain ⟨K, ⟨iso⟩⟩ := isContained_iff_exists_iso_subgraph.mp hc
  let c := Copy.ofLE F G le
  refine ⟨K.map c.toHom, ⟨(c.isoSubgraphMap K).comp iso⟩, ?_⟩
  rw [Subgraph.edgeSet_map]
  change Sym2.map id '' K.edgeSet ⊆ _
  simpa using K.edgeSet_subset

private theorem alter {V W : Type} [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (pairs : ∀ K : G.Subgraph, Nonempty (H ≃g K.coe) →
      ∃ a b, a ∈ K.edgeSet ∧ b ∈ K.edgeSet ∧ a ≠ b)
    (B : ℕ) (few : G.copyCount H ≤ B * G.edgeSet.ncard) :
    ∃ F : SimpleGraph V, H.Free F ∧ G.edgeSet.ncard ≤ (4 * B + 4) * F.edgeSet.ncard := by
  classical
  let C := Finset.univ.filter (fun K : G.Subgraph => Nonempty (H ≃g K.coe))
  have getPair (i : ↥C) := pairs i.val (mem_filter.mp i.property).2
  choose a b ha hb hne using getPair
  obtain ⟨U, hu, avoid, bound⟩ := selectEdges a b hne (2 * B + 2)
    G.edgeFinset univ
  let F := fromEdgeSet (U : Set (Sym2 V))
  have he : F.edgeSet = ↑U := by
    unfold F
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm Set.sdiff_subset (fun x hx =>
      ⟨hx, G.not_isDiag_of_mem_edgeFinset (hu hx)⟩)
  have le : F ≤ G := edgeSet_subset_edgeSet.mp (by
    rw [he]
    exact fun x hx => mem_edgeFinset.mp (hu hx))
  have free : H.Free F := by
    intro hc
    obtain ⟨K, iso, sub⟩ := liftCopy H le hc
    let i : ↥C := ⟨K, mem_filter.mpr ⟨mem_univ _, iso⟩⟩
    rw [he] at sub
    exact avoid i (mem_univ _) (sub (ha i)) (sub (hb i))
  refine ⟨F, free, ?_⟩
  rw [he, Set.ncard_coe_finset]
  rw [card_univ, Fintype.card_coe, ← card_edgeSet, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card'] at bound
  have hc : C.card ≤ B * G.edgeSet.ncard := few
  exact estimate B _ _ _ bound hc

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2_H2_R1.H2 := by
  intro k hk B m n hm G
  obtain ⟨r, hr⟩ : ∃ r, 2 * k = r + 3 := ⟨2 * k - 3, by omega⟩
  rw [hr]
  intro few
  obtain ⟨F, free, bound⟩ := alter G _ (cyclePair r) B few
  exact bound.trans (Nat.mul_le_mul_left _ (paddedBound hm F free))
