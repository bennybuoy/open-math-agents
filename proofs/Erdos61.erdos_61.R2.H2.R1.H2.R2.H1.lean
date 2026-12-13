import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1_H2_R2

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R2.H1 := by
  classical
  constructor
  · intro G
    have one (F : SimpleGraph (Fin 1)) : 1 ≤ F.cliqueNum := by
      have h : F.IsClique (↑({0} : Finset (Fin 1))) := by simp
      simpa using h.card_le_cliqueNum
    simpa using Nat.mul_le_mul (one Gᶜ) (one G)
  rintro n t s G b ht _ ⟨sep, cross⟩
  have pack (F : SimpleGraph (Fin n))
      (adj : ∀ i j, i ≠ j → ∀ x y, F.Adj (b i x) (b j y)) :
      ∃ i, t * ((F.comap (b i)).indepNum * (F.comap (b i)).cliqueNum) ≤
        F.indepNum * F.cliqueNum := by
    choose C hc using fun i => (F.comap (b i)).exists_isNClique_cliqueNum
    let D := fun i => (C i).map (b i)
    have dis : (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint D := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨y, _, he⟩ := Finset.mem_map.mp hw
      exact sep i j hij x y he.symm
    have cl : F.IsClique (↑(Finset.univ.biUnion D)) := by
      intro u hu v hv huv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
      by_cases e : i = j
      · subst j
        exact (hc i).isClique hx hy (fun h => huv (congrArg (b i) h))
      exact adj i j e x y
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun j => (F.comap (b j)).cliqueNum) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have bound : t * (F.comap (b i)).cliqueNum ≤ F.cliqueNum := by
      apply le_trans _ cl.card_le_cliqueNum
      rw [Finset.card_biUnion dis]
      calc
        _ = ∑ _j : Fin t, (F.comap (b i)).cliqueNum := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => by
          simpa only [D, Finset.card_map, (hc j).card_eq] using
            (hmin j hj).trans_eq (hc j).card_eq.symm
    obtain ⟨A, hA⟩ := (F.comap (b i)).exists_isNIndepSet_indepNum
    have ind : F.IsIndepSet (↑(A.map (b i))) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hA.isIndepSet hx hy (fun h => huv (congrArg (b i) h))
    refine ⟨i, ?_⟩
    rw [mul_left_comm]
    exact Nat.mul_le_mul (by simpa [hA.card_eq] using ind.card_le_indepNum) bound
  rcases cross with h | h
  · exact pack G h
  obtain ⟨i, hi⟩ := pack Gᶜ fun i j e x y => ⟨sep i j e x y, h i j e x y⟩
  have eq : Gᶜ.comap (b i) = (G.comap (b i))ᶜ := by
    ext x y
    simp [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
  rw [eq, indepNum_compl, cliqueNum_compl, indepNum_compl, cliqueNum_compl,
    mul_comm _ (G.comap (b i)).indepNum, mul_comm G.cliqueNum] at hi
  exact ⟨i, hi⟩
