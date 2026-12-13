import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R2

/-!
It suffices to enumerate saturated graphs. The lower intervals under these graphs
cover the entire free family, and passing to subgraphs costs at most one extra
extremal number in the exponent.
-/

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R2_H2_R1

open Filter SimpleGraph

/-- A spanning subgraph is determined by a subset of the host's edges. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (Set.Iic G).ncard ≤ 2 ^ G.edgeSet.ncard

/-- Count only H-free graphs for which every missing edge creates a copy of H. -/
def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic →
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) | Maximal H.Free G}.ncard ≤
        2 ^ (C * extremalNumber n H)

theorem interval_bound : H1 := by
  intro n G
  rw [← Set.ncard_powerset]
  exact Set.ncard_le_ncard_of_injOn SimpleGraph.edgeSet
    (fun _ h => edgeSet_mono h) edgeSet_injective.injOn

theorem main : H1 → H2 → OMA.R_Erdos59_erdos_59_variants_big_o_R2.H2 := by
  classical
  intro hsub hsat k H hH
  obtain ⟨C, hC⟩ := hsat k H hH
  refine ⟨C + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [hC] with n hn
  let S := {G : SimpleGraph (Fin n) | Maximal H.Free G}
  let T := (Set.toFinite S).toFinset
  have memT (G : SimpleGraph (Fin n)) : G ∈ T ↔ Maximal H.Free G :=
    Set.Finite.mem_toFinset _
  have cover : {G : SimpleGraph (Fin n) | H.Free G} ⊆ ⋃ M ∈ T, Set.Iic M := by
    intro G hG
    obtain ⟨M, hle, hm⟩ := Finite.exists_le_maximal (show H.Free G from hG)
    exact Set.mem_iUnion₂.mpr ⟨M, (memT M).mpr hm, hle⟩
  have ht : T.card ≤ 2 ^ (C * extremalNumber n H) := by
    exact (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm.le.trans hn
  calc
    Erdos59.numFree H n ≤ (⋃ M ∈ T, Set.Iic M).ncard := Set.ncard_le_ncard cover
    _ ≤ ∑ M ∈ T, (Set.Iic M).ncard := T.set_ncard_biUnion_le Set.Iic
    _ ≤ ∑ _M ∈ T, 2 ^ extremalNumber n H := by
      refine Finset.sum_le_sum fun M hm => (hsub n M).trans ?_
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, Fintype.card_fin] using
        card_edgeFinset_le_extremalNumber ((memT M).mp hm).1
    _ = T.card * 2 ^ extremalNumber n H := by simp
    _ ≤ 2 ^ (C * extremalNumber n H) * 2 ^ extremalNumber n H :=
      Nat.mul_le_mul_right _ ht
    _ = 2 ^ ((C + 1) * extremalNumber n H) := by rw [add_mul, one_mul, pow_add]

end OMA.R_Erdos59_erdos_59_variants_big_o_R2_H2_R1
