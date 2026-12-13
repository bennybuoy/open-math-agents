import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R1

/-- Finite hypergraph deletion lemma. Take a maximum packing and embed into
the complement of its union. Any forbidden image would extend the packing. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : Finset (Fin (2 * n)) → Prop), ¬ P ∅ →
    (∀ F : Finset (Finset (Fin (2 * n))), (∀ T ∈ F, P T) →
    (∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U) →
    (F.biUnion id).card ≤ n) →
    ∃ f : Fin n ↪ Fin (2 * n), ∀ S : Finset (Fin n), ¬ P (S.map f)

/-- Only control vertex-disjoint monochromatic cliques. Arbitrarily many
overlapping cliques can remain, and the two colors share the packing budget. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ c : Fin (2 * n) → Fin (2 * n) → Bool, (∀ x y, c x y = c y x) ∧
      let P := fun T : Finset (Fin (2 * n)) => T.card = k ∧
        ∃ b : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = b
      ∀ F : Finset (Finset (Fin (2 * n))), (∀ T ∈ F, P T) →
        (∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U) →
        (F.biUnion id).card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R3.H2 := by
  intro hdel hpack a
  obtain ⟨M, hM⟩ := hpack a
  refine ⟨M, fun s hs => ?_⟩
  let k := 2 * (2 * s + 1)
  let n := a * (k * 2 ^ (2 * s + 1))
  let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  obtain ⟨c, hsym, hp⟩ := hM s hs
  obtain ⟨f, hf⟩ := hdel n _ (by simp [k]) hp
  let C := E.filter (fun p => c (f p.1) (f p.2) = true)
  let Φ : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → ℝ :=
    fun R B => if R ⊆ C ∧ Disjoint B C then 0 else 1
  refine ⟨Φ, by simp [Φ], ?_, ?_⟩
  · intro R B hR hB _ hne
    obtain ⟨e, he, hout⟩ := Finset.exists_of_ssubset
      (show R ∪ B ⊂ E from ⟨Finset.union_subset hR hB,
        fun h => hne (Finset.Subset.antisymm (Finset.union_subset hR hB) h)⟩)
    refine ⟨e, Finset.mem_sdiff.mpr ⟨he, hout⟩, ?_⟩
    by_cases h : R ⊆ C ∧ Disjoint B C
    · by_cases hc : e ∈ C
      · have hi : insert e R ⊆ C ∧ Disjoint B C := ⟨Finset.insert_subset hc h.1, h.2⟩
        apply min_le_of_left_le
        simp only [Φ, if_pos hi, if_pos h, le_refl]
      · have hi : R ⊆ C ∧ Disjoint (insert e B) C :=
          ⟨h.1, Finset.disjoint_insert_left.mpr ⟨hc, h.2⟩⟩
        apply min_le_of_right_le
        simp only [Φ, if_pos hi, if_pos h, le_refl]
    · apply min_le_of_left_le
      simp only [Φ, if_neg h]
      split <;> norm_num
  · intro R hR S hS hm
    change 1 ≤ Φ R (E \ R)
    unfold Φ
    split
    · rename_i h
      exfalso
      apply hf S
      refine ⟨by simpa using hS, ?_⟩
      have liftColor (b : Bool)
          (hb : ∀ u ∈ S, ∀ v ∈ S, u < v → c (f u) (f v) = b) :
          ∀ x ∈ S.map f, ∀ y ∈ S.map f, x ≠ y → c x y = b := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        rcases lt_or_gt_of_ne (show u ≠ v from fun e => hxy (congrArg f e)) with huv | hvu
        · exact hb u hu v hv huv
        · exact (hsym _ _).trans (hb v hv u hu hvu)
      rcases hm with hr | hb
      · exact ⟨true, liftColor true fun u hu v hv huv =>
          (Finset.mem_filter.mp (h.1 (hr u hu v hv huv))).2⟩
      · refine ⟨false, liftColor false ?_⟩
        intro u hu v hv huv
        have he := hb u hu v hv huv
        exact Bool.eq_false_iff.mpr fun ht => Finset.disjoint_left.mp h.2 he
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, ht⟩)
    · exact le_rfl

end OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R1
