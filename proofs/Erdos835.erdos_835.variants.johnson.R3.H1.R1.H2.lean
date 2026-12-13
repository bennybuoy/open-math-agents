import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R3_H1_R1

/-! Centered block weights and inclusion-exclusion for the derived design. -/
open Finset

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R3_H1_R1.H2 := by
  classical
  intro B design S hs hz hn
  let V : Finset (Fin 32) := univ.erase 0
  let P := V.powersetCard 15
  let f (U : Finset (Fin 32)) : ℤ := if B (insert 0 U) then 16 else -1
  let F (T : Finset (Fin 32)) := ∑ U ∈ P with T ⊆ U, f U
  have star (T : Finset (Fin 32)) (ht : T ⊆ V) (hc : T.card = 14) : F T = 0 := by
    have h0 : 0 ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
    obtain ⟨a, ⟨ha, hb⟩, hu⟩ := design (insert 0 T)
      (by rw [card_insert_of_notMem h0, hc]) (mem_insert_self ..)
    have eq : (∑ b ∈ (insert 0 T)ᶜ, f (insert b T)) = F T := by
      apply sum_bij (fun b _ => insert b T)
      · intro b h
        obtain ⟨h1,h2⟩ := not_or.mp (mt mem_insert.mpr (mem_compl.mp h))
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset (mem_erase.mpr ⟨h1, mem_univ _⟩) ht,
            by rw [card_insert_of_notMem h2, hc]⟩, subset_insert ..⟩
      · intro b h c _ e
        exact (mem_insert.mp (e ▸ mem_insert_self b T : b ∈ insert c T)).resolve_right
          (fun h' => mem_compl.mp h (mem_insert_of_mem h'))
      · intro U h
        obtain ⟨hU,ts⟩ := mem_filter.mp h
        obtain ⟨uv,uc⟩ := mem_powersetCard.mp hU
        obtain ⟨b,bu,bt⟩ := not_subset.mp (show ¬ U ⊆ T from
          fun h => by have := card_le_card h; omega)
        exact ⟨b, mem_compl.mpr (by simp [bt, (mem_erase.mp (uv bu)).1]),
          eq_of_subset_of_card_le (insert_subset bu ts)
            (by rw [card_insert_of_notMem bt, hc, uc])⟩
      · intros; rfl
    rw [← eq, ← add_sum_erase _ _ ha]
    have neg (b : Fin 32) (h : b ∈ ((insert 0 T)ᶜ : Finset _).erase a) :
        f (insert b T) = -1 := by
      obtain ⟨ne,hm⟩ := mem_erase.mp h
      unfold f
      rw [insert_comm]
      exact if_neg fun h' => ne (hu b ⟨hm,h'⟩)
    rw [sum_congr rfl neg, sum_const, card_erase_of_mem ha, card_compl,
      Fintype.card_fin, card_insert_of_notMem h0, hc]
    unfold f
    rw [insert_comm, if_pos hb]
    norm_num
  have zero (n : ℕ) (T : Finset (Fin 32)) (ht : T ⊆ V) (hc : T.card + n = 14) :
      F T = 0 := by
    induction n generalizing T with
    | zero => exact star T ht (by omega)
    | succ n ih =>
      have e : (∑ b ∈ V \ T, F (insert b T)) = 0 :=
        sum_eq_zero fun b h => ih _ (insert_subset (mem_sdiff.mp h).1 ht)
          (by rw [card_insert_of_notMem (mem_sdiff.mp h).2]; omega)
      have iden (b : Fin 32) : F (insert b T) =
          ∑ U ∈ P with T ⊆ U, if b ∈ U then f U else 0 := by
        rw [← sum_filter, filter_filter]
        simp only [F, insert_subset_iff, and_comm]
      simp_rw [iden] at e
      rw [sum_comm] at e
      have cnt (U : Finset (Fin 32)) (h : U ∈ P.filter (T ⊆ ·)) :
          (∑ b ∈ V \ T, if b ∈ U then f U else 0) = ((15 - T.card : ℕ) : ℤ) * f U := by
        obtain ⟨hu,tu⟩ := mem_filter.mp h
        obtain ⟨uv,uc⟩ := mem_powersetCard.mp hu
        have he : (V \ T).filter (· ∈ U) = U \ T := by
          ext b
          simp only [mem_filter, mem_sdiff]
          exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨uv h.1,h.2⟩,h.1⟩⟩
        rw [← sum_filter, he, sum_const, card_sdiff_of_subset tu, uc, nsmul_eq_mul]
      rw [sum_congr rfl cnt, ← mul_sum] at e
      exact (mul_eq_zero.mp e).resolve_left (by omega)
  have sv : S ⊆ V := fun b hb => mem_erase.mpr
    ⟨fun e => hz (e ▸ hb), mem_univ _⟩
  have total : (∑ T ∈ S.powerset, (-1 : ℤ)^T.card * F T) = 1 := by
    rw [sum_eq_single_of_mem S (mem_powerset.mpr Subset.rfl)]
    · have he : P.filter (S ⊆ ·) = {S} := by
        ext U
        rw [mem_filter, mem_singleton]
        exact ⟨fun h => (eq_of_subset_of_card_le h.2
          (by rw [(mem_powersetCard.mp h.1).2, hs])).symm,
          by rintro rfl; exact ⟨mem_powersetCard.mpr ⟨sv, hs⟩, Subset.rfl⟩⟩
      unfold F
      rw [he, sum_singleton, hs]
      norm_num [f, hn]
    · intro T ht ne
      have ts := mem_powerset.mp ht
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts, ne⟩)
      rw [zero (14 - T.card) T (ts.trans sv) (by omega), mul_zero]
  unfold F at total
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero] at total
  rw [sum_comm] at total
  by_contra fail
  apply absurd total (ne_of_lt (lt_of_le_of_lt (sum_nonpos ?_) zero_lt_one))
  intro U hu
  obtain ⟨uv,uc⟩ := mem_powersetCard.mp hu
  have he : S.powerset.filter (· ⊆ U) = (S ∩ U).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, Finset.subset_inter_iff]
  rw [← sum_filter, he, ← sum_mul, sum_powerset_neg_one_pow_card]
  split
  next hi =>
      have dis := disjoint_iff_inter_eq_empty.mpr hi
      have h0 : 0 ∉ U := fun h => (mem_erase.mp (uv h)).1 rfl
      let W := S ∪ insert 0 U
      have wc : W.card = 31 := by
        have hd : Disjoint S (insert 0 U) := by
          rw [disjoint_insert_right]
          exact ⟨hz,dis⟩
        unfold W
        rw [card_union_of_disjoint hd, hs, card_insert_of_notMem h0, uc]
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Wᶜ.card by
        rw [card_compl, Fintype.card_fin, wc]; decide)
      have out := mem_compl.mp ha
      simp only [W, mem_union, mem_insert, not_or] at out
      have eq : (insert a S)ᶜ = insert 0 U := by
        symm
        apply eq_of_subset_of_card_le
        · intro b hb
          apply mem_compl.mpr
          intro h
          rcases mem_insert.mp h with rfl | h
          · exact (not_or.mpr out.2) (mem_insert.mp hb)
          · rcases mem_insert.mp hb with rfl | hb
            · exact hz h
            · exact disjoint_left.mp dis h hb
        · rw [card_compl, Fintype.card_fin, card_insert_of_notMem out.1, hs,
            card_insert_of_notMem h0, uc]
      have nf : ¬ B (insert 0 U) := fun h => fail
        ⟨a, mem_compl.mpr out.1, out.2.1, eq.symm ▸ h⟩
      norm_num [f, nf]
  · simp
