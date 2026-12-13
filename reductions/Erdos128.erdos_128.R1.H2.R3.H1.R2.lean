import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R2

open Classical Finset

/-- An independent core rules out its entire square of ordered pairs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A S : Finset V),
    G.IsIndepSet (A : Set V) → A ⊆ S →
    (∑ v ∈ S, (S.filter (G.Adj v)).card) + A.card ^ 2 ≤ S.card ^ 2

/-- Remaining case. For even order this forces the independence number
below sqrt(21)/10 times the order, and hence bounds every neighborhood too. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ A : Finset V, G.IsIndepSet (A : Set V) →
      Fintype.card V ^ 2 + 25 * A.card ^ 2 < 25 * (Fintype.card V / 2) ^ 2) →
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

lemma independent_bound : H1 := by
  intro V _ G A S hi hs
  rw [SimpleGraph.isIndepSet_iff] at hi
  have h : ∀ v ∈ S, (S.filter (G.Adj v)).card +
      (if v ∈ A then A.card else 0) ≤ S.card := by
    intro v _
    split_ifs with hv
    · have hd : Disjoint (S.filter (G.Adj v)) A := by
        refine disjoint_left.mpr ?_
        intro w hw ha
        have he := (mem_filter.mp hw).2
        exact hi hv ha he.ne he
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) hs)
    · simp only [add_zero]; exact card_le_card (filter_subset _ _)
  have hb := sum_le_sum h
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hs, sum_const,
    sum_const, smul_eq_mul, smul_eq_mul] at hb
  simpa only [sq] using hb

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3.H1 := by
  intro bound small V _ G ht hl hu
  by_cases h : ∀ A : Finset V, G.IsIndepSet (A : Set V) →
      Fintype.card V ^ 2 + 25 * A.card ^ 2 < 25 * (Fintype.card V / 2) ^ 2
  · obtain ⟨S, he, hb⟩ := small V G ht hl hu h
    exact ⟨S, by omega, hb⟩
  push Not at h
  obtain ⟨A, hi, ha⟩ := h
  by_cases hc : Fintype.card V / 2 ≤ A.card
  · exact ⟨A, by omega, by have := bound V G A A hi (Subset.refl _); omega⟩
  obtain ⟨S, hs, _, he⟩ := exists_subsuperset_card_eq (subset_univ A)
    (le_of_not_ge hc) (by rw [card_univ]; omega)
  have hb := bound V G A S hi hs
  rw [he] at hb
  exact ⟨S, by omega, by omega⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R2
