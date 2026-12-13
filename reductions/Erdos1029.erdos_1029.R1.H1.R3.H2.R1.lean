import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R3

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R3_H2_R1

/-- Vertex alteration. Delete one representative of each forbidden set and
embed the desired vertices into the survivors. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (2 * n)))), F.card ≤ n →
    (∀ T ∈ F, T.Nonempty) →
    ∃ f : Fin n ↪ Fin (2 * n), ∀ T ∈ F, ¬ (↑T : Set (Fin (2 * n))) ⊆ Set.range f

/-- A sparse cover of the monochromatic cliques. A single witness can account
for many cliques containing it. In particular a bound of n on the number
of monochromatic k-sets suffices for positive k. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (G : SimpleGraph (Fin (2 * n))) (F : Finset (Finset (Fin (2 * n)))),
      F.card ≤ n ∧ (∀ T ∈ F, T.Nonempty) ∧
      ∀ S : Finset (Fin (2 * n)), S.card = k →
        (G.IsClique (↑S : Set _) ∨ Gᶜ.IsClique (↑S : Set _)) →
        ∃ T ∈ F, T ⊆ S

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R3.H2 := by
  classical
  intro del cover a
  obtain ⟨M, hM⟩ := cover a
  refine ⟨M, fun s hs => ?_⟩
  let k := 2 * (2 * s)
  let n := a * (k * 2 ^ (2 * s))
  let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  obtain ⟨G, F, hsize, hne, hcover⟩ := hM s hs
  obtain ⟨f, hf⟩ := del n F hsize hne
  have safe (S : Finset (Fin n)) (hc : S.card = k) :
      ¬ (G.IsClique (↑(S.map f) : Set _) ∨ Gᶜ.IsClique (↑(S.map f) : Set _)) := by
    intro h
    obtain ⟨T, ht, hsub⟩ := hcover (S.map f) (by rw [Finset.card_map, hc]) h
    apply hf T ht
    intro x hx
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp (hsub hx)
    exact ⟨u, hu⟩
  have liftClique (H : SimpleGraph (Fin (2 * n))) (S : Finset (Fin n))
      (hadj : ∀ u ∈ S, ∀ v ∈ S, u < v → H.Adj (f u) (f v)) :
      H.IsClique (↑(S.map f) : Set _) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    rcases lt_or_gt_of_ne (fun h : u = v => hxy (congrArg f h)) with h | h
    · exact hadj u hu v hv h
    · exact (hadj v hv u hu h).symm
  let D := E.filter (fun p => G.Adj (f p.1) (f p.2))
  let Φ := fun R B : Finset (Fin n × Fin n) =>
    if R ⊆ D ∧ Disjoint B D then (0 : ℝ) else 1
  refine ⟨Φ, by simp [Φ], ?_, ?_⟩
  · intro R B hr hb _ hinc
    obtain ⟨e, he⟩ := Finset.exists_of_ssubset
      (show R ∪ B ⊂ E from ⟨Finset.union_subset hr hb,
        fun h => hinc (Finset.Subset.antisymm (Finset.union_subset hr hb) h)⟩)
    refine ⟨e, Finset.mem_sdiff.mpr he, ?_⟩
    by_cases h : R ⊆ D ∧ Disjoint B D
    · by_cases hd : e ∈ D
      · apply min_le_of_left_le
        simp [Φ, h, Finset.insert_subset hd h.1, h.2, h.1]
      · apply min_le_of_right_le
        simp [Φ, h.1, h.2, Finset.disjoint_insert_left, hd]
    · apply min_le_of_left_le
      simp only [Φ, if_neg h]
      split <;> norm_num
  · intro R _ S hc mono
    change 1 ≤ Φ R (E \ R)
    unfold Φ
    split
    · rename_i h
      exfalso
      apply safe S hc
      rcases mono with red | blue
      · left
        apply liftClique G S
        intro u hu v hv huv
        exact (Finset.mem_filter.mp (h.1 (red u hu v hv huv))).2
      · right
        apply liftClique Gᶜ S
        intro u hu v hv huv
        have hp := blue u hu v hv huv
        apply (G.compl_adj _ _).2
        refine ⟨f.injective.ne huv.ne, fun ha => ?_⟩
        exact Finset.disjoint_left.mp h.2 hp
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, ha⟩)
    · exact le_rfl

end OMA.R_Erdos1029_erdos_1029_R1_H1_R3_H2_R1
