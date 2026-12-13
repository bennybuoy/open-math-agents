import OMAReductions.R_Erdos567_erdos_567_parts_i_R2

/- Peel vertices of degree at most three before embedding. The remaining problem
only concerns minimum degree four inside the set being embedded, and red
degrees below a quarter of the host order. A neighbourhood descent pays a
constant factor for the latter restriction. Clique lifting follows @MBimrose
in the parent reduction. -/
open SimpleGraph

namespace OMA.R_Erdos567_erdos_567_parts_i_R2_H2_R1

/-- One greedy extension in a host with bounded red degrees. -/
def H1 : Prop :=
  ∀ {n D : ℕ} {β : Type} [Fintype β] (H : SimpleGraph (Fin n)) (C : SimpleGraph β)
    [DecidableRel H.Adj] [DecidableRel C.Adj],
    (∀ x, C.degree x < D) → n + 3 * D ≤ Fintype.card β →
    ∀ (S : Finset (Fin n)) (v : Fin n), v ∈ S →
    (S.filter (H.Adj v)).card ≤ 3 → (∃ f : Fin n → β, Set.InjOn f ↑(S.erase v) ∧
    ∀ u ∈ (S.erase v), ∀ w ∈ (S.erase v), H.Adj u w → Cᶜ.Adj (f u) (f w)) → (∃ f : Fin n → β, Set.InjOn f ↑S ∧
    ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → Cᶜ.Adj (f u) (f v))

/-- Only internal edges are charged, counted in both orientations. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ {n : ℕ} {β : Type} [Fintype β]
    (H : SimpleGraph (Fin n)) (C : SimpleGraph β)
    [DecidableRel H.Adj] [DecidableRel C.Adj] (S : Finset (Fin n)),
    S.Nonempty → (∀ v ∈ S, 4 ≤ (S.filter (H.Adj v)).card) →
    k * (∑ v ∈ S, (S.filter (H.Adj v)).card) ≤ Fintype.card β →
    (∀ x, 4 * C.degree x < Fintype.card β) →
    ¬ Erdos567.Q3 ⊑ C → (∃ f : Fin n → β, Set.InjOn f ↑S ∧
    ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → Cᶜ.Adj (f u) (f v))

theorem h1_proved : H1 := by
  classical
  rintro n D β _ H C _ _ hd hsize S v hv hlow ⟨f, hi, ha⟩
  let T := S.erase v
  let U := S.filter (H.Adj v)
  let B := U.biUnion (fun w => C.neighborFinset (f w))
  have hb : B.card ≤ 3 * D :=
    (Finset.card_biUnion_le_card_mul U (fun w => C.neighborFinset (f w)) D
      (fun w _ => by simpa using (hd (f w)).le)).trans (Nat.mul_le_mul_right D hlow)
  have ht : T.card < n := by
    have h := Finset.card_lt_card (Finset.erase_ssubset hv)
    exact lt_of_lt_of_le h (by simpa using S.card_le_univ)
  have hlt : (T.image f ∪ B).card < (Finset.univ : Finset β).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt (Finset.card_union_le _ _)
      (lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (lt_of_le_of_lt Finset.card_image_le ht) hb) hsize)
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have fresh : ∀ w ∈ T, x ≠ f w := fun w hw he =>
    hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, he.symm⟩))
  have blue : ∀ w ∈ T, H.Adj v w → Cᶜ.Adj x (f w) := by
    intro w hw he
    rw [compl_adj]
    exact ⟨fresh w hw, fun h => hx (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hw).2, he⟩,
        by simpa using h.symm⟩))⟩
  refine ⟨fun w => if w = v then x else f w, ?_, ?_⟩
  · intro a ha' b hb' e
    by_cases aeq : a = v <;> by_cases beq : b = v
    · exact aeq.trans beq.symm
    · exact False.elim (fresh b (Finset.mem_erase.mpr ⟨beq, hb'⟩) (by simpa [aeq, beq] using e))
    · exact False.elim (fresh a (Finset.mem_erase.mpr ⟨aeq, ha'⟩) (by simpa [aeq, beq] using e.symm))
    · exact hi (Finset.mem_erase.mpr ⟨aeq, ha'⟩) (Finset.mem_erase.mpr ⟨beq, hb'⟩)
        (by simpa [aeq, beq] using e)
  · intro a ha' b hb' e
    by_cases aeq : a = v
    · subst a
      have h := e.ne.symm
      simpa [h] using blue b (Finset.mem_erase.mpr ⟨h, hb'⟩) e
    by_cases beq : b = v
    · subst b
      simpa [aeq] using (blue a (Finset.mem_erase.mpr ⟨aeq, ha'⟩) e.symm).symm
    simpa [aeq, beq] using ha a (Finset.mem_erase.mpr ⟨aeq, ha'⟩) b
      (Finset.mem_erase.mpr ⟨beq, hb'⟩) e
private lemma fin_zero_or_succ {m : ℕ} (i : Fin (m + 1)) :
    i = 0 ∨ ∃ j : Fin m, i = j.succ := by
  rcases Nat.eq_zero_or_pos i.val with h | h
  · left
    exact Fin.ext (by simpa using h)
  · right
    exact ⟨⟨i.val - 1, by omega⟩, by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega⟩

private theorem descend {n M : ℕ} (H : SimpleGraph (Fin n))
    (base : ∀ {β : Type} [Fintype β] (C : SimpleGraph β) [DecidableRel C.Adj],
      ∀ D : ℕ, M ≤ D → 4 * D ≤ Fintype.card β → (∀ x, C.degree x < D) →
      ¬ Erdos567.Q3 ⊑ C → H ⊑ Cᶜ) :
    ∀ (r : ℕ) {β : Type} [Fintype β] (C : SimpleGraph β) [DecidableRel C.Adj],
      ¬ Erdos567.Q3 ⊑ C → 4 ^ r * M ≤ Fintype.card β →
      completeGraph (Fin r) ⊑ C ∨ H ⊑ Cᶜ := by
  intro r
  induction r with
  | zero => exact fun _ _ _ _ => Or.inl SimpleGraph.IsContained.of_isEmpty
  | succ r ih =>
    intro β _ C _ hfree hcard
    by_cases hmax : ∃ x : β, 4 ^ r * M ≤ C.degree x
    · obtain ⟨x, hx⟩ := hmax
      -- the neighbourhood of a vertex of large degree
      have hcard_s : 4 ^ r * M
          ≤ Fintype.card ↥(↑(C.neighborFinset x) : Set β) := by
        have hc : Fintype.card ↥(↑(C.neighborFinset x) : Set β) = C.degree x := by
          rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
          rfl
        omega
      rcases ih (C.induce (↑(C.neighborFinset x) : Set β)) (fun h => hfree (h.trans ⟨⟨⟨Subtype.val, fun {_ _} he => he⟩, Subtype.val_injective⟩⟩)) hcard_s with hclique | hH
      · -- a copy of `K_r` inside the neighbourhood, plus `x`, is a copy of `K_{r+1}`
        obtain ⟨⟨f, hfmap⟩, hfinj⟩ := hclique
        have hfs : ∀ i : Fin r, C.Adj x ↑(f i) := by
          intro i
          have hmem : ↑(f i) ∈ C.neighborFinset x := (f i).2
          rw [SimpleGraph.mem_neighborFinset] at hmem
          exact hmem
        let g : Fin (r + 1) → β := fun u =>
          Fin.cons (α := fun _ => β) x (fun i : Fin r => (↑(f i) : β)) u
        have g0 : g 0 = x := by simp [g]
        have gs : ∀ i : Fin r, g i.succ = ↑(f i) := fun i => by simp [g]
        refine Or.inl ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · -- adjacency preservation
          intro u v huv
          change C.Adj (g u) (g v)
          rw [completeGraph_eq_top, top_adj] at huv
          rcases fin_zero_or_succ u with rfl | ⟨i, rfl⟩
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · exact absurd rfl huv
            · rw [g0, gs j]; exact hfs j
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · rw [gs i, g0]; exact (hfs i).symm
            · rw [gs i, gs j]
              have hne : i ≠ j := by intro h; exact huv (by rw [h])
              exact hfmap (by rw [completeGraph_eq_top, top_adj]; exact hne)
        · -- injectivity
          intro u v huv
          change g u = g v at huv
          rcases fin_zero_or_succ u with rfl | ⟨i, rfl⟩
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · rfl
            · rw [g0, gs j] at huv
              have hmem : ↑(f j) ∈ C.neighborFinset x := (f j).2
              rw [← huv] at hmem
              exact absurd hmem (by simp)
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · rw [g0, gs i] at huv
              have hmem : ↑(f i) ∈ C.neighborFinset x := (f i).2
              rw [huv] at hmem
              exact absurd hmem (by simp)
            · rw [gs i, gs j] at huv
              rw [show i = j from hfinj (Subtype.ext huv)]
      · -- `H` embeds into the complement of the full graph as well
        refine Or.inr (hH.trans ⟨⟨⟨Subtype.val, ?_⟩, Subtype.val_injective⟩⟩)
        intro u v huv
        simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj] at huv ⊢
        exact ⟨fun h => huv.1 (Subtype.ext h), huv.2⟩
    · push Not at hmax
      refine Or.inr (base C (4 ^ r * M) ?_ ?_ hmax hfree)
      · exact Nat.le_mul_of_pos_left M (by positivity)
      · rw [pow_succ, mul_comm (4 ^ r), mul_assoc] at hcard
        exact hcard

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_i_R2.H2 := by
  classical
  rintro step ⟨k, hk, core⟩
  let L := 4 ^ 8 * (4 + k * 2)
  refine ⟨(L : ℝ), by unfold L; positivity, ?_⟩
  intro n H inst hn hno _
  let M := (4 + k * 2) * H.edgeSet.ncard
  have hnM : n + 1 ≤ M := (OMA.R_Erdos567_erdos_567_parts_i_R2.n_add_one_le_four_mul_edgeSet_ncard
    n H hn hno).trans (Nat.mul_le_mul_right _ (by omega))
  have base : ∀ {β : Type} [Fintype β] (C : SimpleGraph β) [DecidableRel C.Adj],
      ∀ D : ℕ, M ≤ D → 4 * D ≤ Fintype.card β → (∀ x, C.degree x < D) →
      ¬ Erdos567.Q3 ⊑ C → H ⊑ Cᶜ := by
    intro β _ C _ D hD hs hd hf
    suffices all : ∀ S : Finset (Fin n), (∃ f : Fin n → β, Set.InjOn f ↑S ∧
    ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → Cᶜ.Adj (f u) (f v)) by
      obtain ⟨f, hi, ha⟩ := all Finset.univ
      exact ⟨⟨⟨f, fun {u v} h => ha u (by simp) v (by simp) h⟩,
        fun {u v} h => hi (by simp) (by simp) h⟩⟩
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with he | he
      · subst S
        obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card β by omega)
        exact ⟨fun _ => x, by simp, by simp⟩
      by_cases low : ∃ v ∈ S, (S.filter (H.Adj v)).card ≤ 3
      · obtain ⟨v, hv, hl⟩ := low
        exact step H C hd (by omega) S v hv hl (ih _ (Finset.erase_ssubset hv))
      push Not at low
      apply core H C S he low _ (fun x => by have := hd x; omega) hf
      have sum : ∑ v : Fin n, H.degree v = 2 * H.edgeSet.ncard := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
        exact congrArg (fun t => 2 * t) (Set.fintypeCard_eq_ncard H.edgeSet)
      calc
        _ ≤ k * (∑ v ∈ S, H.degree v) := by
          apply Nat.mul_le_mul_left
          apply Finset.sum_le_sum
          intro v _
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by simpa using (Finset.mem_filter.mp hw).2)
        _ ≤ k * (∑ v : Fin n, H.degree v) := Nat.mul_le_mul_left _
          (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
        _ ≤ M := by rw [sum, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by omega
  have bound : graphRamsey Erdos567.Q3 H ≤ L * H.edgeSet.ncard := by
    apply Nat.sInf_le
    intro C
    by_cases hf : Erdos567.Q3 ⊑ C
    · exact Or.inl hf
    rcases descend H base 8 C hf (by rw [Fintype.card_fin]; unfold L M; rw [mul_assoc]) with h | h
    · exact Or.inl (OMA.R_Erdos567_erdos_567_parts_i_R2.q3_isContained_of_completeGraph_eight C h)
    · exact Or.inr h
  exact_mod_cast bound

end OMA.R_Erdos567_erdos_567_parts_i_R2_H2_R1
