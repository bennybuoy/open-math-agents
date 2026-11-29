import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2.H2 := by
  classical
  intro k N hk
  let S := (Finset.Icc 1 N).powerset.filter fun t : Finset ℕ =>
    (t : Set ℕ).IsAPOfLengthFree k
  have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
  have he : (∅ : Finset ℕ) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp, ?_⟩
    intro t ht hap
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact False.elim (Set.not_isAPOfLength_empty hpos (ht' ▸ hap))
  obtain ⟨A, hA, hc⟩ := Finset.exists_mem_eq_sup S ⟨_, he⟩ Finset.card
  obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp hs, hc.symm, ?_⟩
  suffices eq : ((A ×ˢ Finset.range (N+1)).filter
      (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)) = A ×ˢ {0} by rw [eq]; simp
  ext ⟨a,d⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ha, _⟩, hp⟩
    refine ⟨ha, ?_⟩
    by_contra hd
    let e : ℕ ↪ ℕ := ⟨fun i => a + i*d, fun i j hij => by
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel hij)⟩
    let T := (Finset.range k).map e
    have hl := hf (T : Set ℕ) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact hp i hi) (by
        refine ⟨a,d, ?_, ?_⟩
        · have hcard : T.card = k := by simp only [T, Finset.card_map, Finset.card_range]
          rw [ENat.card_eq_coe_fintype_card]
          congr 1
          simpa using hcard
        · ext x
          simp [T, e]
          rfl)
    exact (show ¬ (k : ℕ∞) ≤ 1 by exact_mod_cast (show ¬ k ≤ 1 by omega)) hl
  · rintro ⟨ha, rfl⟩
    simp [ha]
