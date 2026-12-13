import OMAReductions.R_Erdos61_erdos_61_R2_H2_R2

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2_H2_R2.H1 := by
  classical
  intro n G S t ht hS colors
  have pack (F : SimpleGraph (Fin n))
      (sparse : ∀ v ∈ S, t * ((S : Set (Fin n)) ∩ F.neighborSet v).ncard ≤ S.card) :
      t ≤ 2 * F.indepNum := by
    let candidates := S.powerset.filter fun (I : Finset (Fin n)) => F.IsIndepSet I
    have ne : candidates.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      simp [IsIndepSet]
    obtain ⟨I, hi, best⟩ := candidates.exists_max_image Finset.card ne
    obtain ⟨sub, ind⟩ := Finset.mem_filter.mp hi
    have inc := Finset.mem_powerset.mp sub
    let N := fun v => S.filter (F.Adj v)
    let B := fun v => insert v (N v)
    have cover : S ⊆ I.biUnion B := by
      intro x hx
      by_contra miss
      have outside (v) (hv : v ∈ I) : x ∉ B v :=
        fun h => miss (Finset.mem_biUnion.mpr ⟨v, hv, h⟩)
      have fresh : x ∉ I := fun h => outside x h (Finset.mem_insert_self _ _)
      have larger : insert x I ∈ candidates := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx inc), ?_⟩
        rw [Finset.coe_insert, ← isClique_compl, isClique_insert]
        refine ⟨by simpa only [isClique_compl] using ind, ?_⟩
        intro v hv hne
        exact ⟨hne, fun adj => outside v hv
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, adj.symm⟩))⟩
      have bad := best _ larger
      rw [Finset.card_insert_of_notMem fresh] at bad
      omega
    have small (v) (hv : v ∈ I) : t * (B v).card ≤ 2 * S.card := by
      have eq : (S : Set (Fin n)) ∩ F.neighborSet v = ↑(N v) := by
        ext x
        simp [N, mem_neighborSet]
      have h := sparse v (inc hv)
      rw [eq, Set.ncard_coe_finset] at h
      apply (Nat.mul_le_mul_left t (Finset.card_insert_le v (N v))).trans
      rw [Nat.mul_add, Nat.mul_one]
      omega
    apply Nat.le_of_mul_le_mul_right _ (ht.trans_le hS)
    calc
      t * S.card ≤ t * ∑ v ∈ I, (B v).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
      _ = ∑ v ∈ I, t * (B v).card := Finset.mul_sum ..
      _ ≤ ∑ _v ∈ I, 2 * S.card := Finset.sum_le_sum small
      _ = I.card * (2 * S.card) := by simp
      _ ≤ F.indepNum * (2 * S.card) := Nat.mul_le_mul_right _ ind.card_le_indepNum
      _ = 2 * F.indepNum * S.card := by ring
  rcases colors with h | h
  · exact (pack G h).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  · have hc := pack Gᶜ h
    rw [indepNum_compl] at hc
    exact hc.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
