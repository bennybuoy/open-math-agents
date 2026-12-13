import OMAReductions.R_Erdos82_erdos_82_R1

namespace OMA.R_Erdos82_erdos_82_R1_H2_R2

open Filter SimpleGraph
open scoped Classical

/-- Greedy pruning. While some vertex has a small color class, record it
and retain its larger color class. With C sufficiently large compared with M,
each step retains at least (C-1)/C of the pool, so after 2*M*k steps
at least 2^(k/2) vertices remain. The recorded vertices have constant
adjacency to all later vertices, with the constant allowed to vary by row. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, 2 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      (∃ T : Finset (Fin (2 ^ k)), 2 ^ (k / 2) ≤ T.card ∧
        ∀ u ∈ T, T.card ≤ C * (T.filter (fun v => G.Adj u v)).card ∧
          T.card ≤ C * (T.filter (fun v => v ≠ u ∧ ¬ G.Adj u v)).card) ∨
      (∃ A : Finset (Fin (2 ^ k)), 2 * (M * k) ≤ A.card ∧
        ∃ r : Fin (2 ^ k) → ℕ, Set.InjOn r (A : Set (Fin (2 ^ k))) ∧
          ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, r u < r v → r u < r w →
            (G.Adj u v ↔ G.Adj u w))

/-- The remaining core concerns only pools where both the graph and
its complement have minimum degree at least a fixed fraction of the order. -/
def H2 : Prop :=
  ∀ C : ℕ, 2 ≤ C → ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)), ∀ T : Finset (Fin (2 ^ k)),
      2 ^ (k / 2) ≤ T.card →
      (∀ u ∈ T, T.card ≤ C * (T.filter (fun v => G.Adj u v)).card ∧
        T.card ≤ C * (T.filter (fun v => v ≠ u ∧ ¬ G.Adj u v)).card) →
      ∃ S : Finset (Fin (2 ^ k)), S ⊆ T ∧ M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R1.H2 := by
  intro h₁ h₂ M
  obtain ⟨C, hC, hp⟩ := h₁ M
  filter_upwards [hp, h₂ C hC M] with k hk hb
  intro G
  rcases hk G with ⟨T, ht, hd⟩ | ⟨A, ha, r, hr, rows⟩
  · obtain ⟨S, _, hs, reg⟩ := hb G T ht hd
    exact ⟨S, hs, reg⟩
  let P := fun u => ∃ v ∈ A, r u < r v ∧ G.Adj u v
  have row : ∀ u ∈ A, ∀ v ∈ A, r u < r v → (G.Adj u v ↔ P u) := by
    intro u hu v hv lt
    refine ⟨fun e => ⟨v, hv, lt, e⟩, ?_⟩
    rintro ⟨w, hw, lw, e⟩
    exact (rows u hu v hv w hw lt lw).mpr e
  have pair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (P u ↔ P v) → (G.Adj u v ↔ P u) := by
    intro u hu v hv ne same
    rcases lt_or_gt_of_ne (fun eq => ne (hr hu hv eq)) with lt | gt
    · exact row u hu v hv lt
    · exact (G.adj_comm u v).trans ((row v hv u hu gt).trans same.symm)
  have count := Finset.card_filter_add_card_filter_not (s := A) P
  by_cases big : M * k ≤ (A.filter P).card
  · let S := A.filter P
    refine ⟨S, big, S.card - 1, ?_⟩
    intro u hu
    obtain ⟨ua, pu⟩ := Finset.mem_filter.mp hu
    have eq : S.filter (fun v => G.Adj u v) = S.erase u := by
      ext v
      rw [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun h => ⟨h.2.ne.symm, h.1⟩, ?_⟩
      rintro ⟨ne, hv⟩
      obtain ⟨va, pv⟩ := Finset.mem_filter.mp hv
      exact ⟨hv, (pair u ua v va ne.symm (iff_of_true pu pv)).mpr pu⟩
    rw [eq, Finset.card_erase_of_mem hu]
  · refine ⟨A.filter (fun u => ¬ P u), by omega, 0, ?_⟩
    intro u hu
    obtain ⟨ua, pu⟩ := Finset.mem_filter.mp hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hv, e⟩ := Finset.mem_filter.mp hv
    obtain ⟨va, pv⟩ := Finset.mem_filter.mp hv
    exact pu ((pair u ua v va e.ne (iff_of_false pu pv)).mp e)

end OMA.R_Erdos82_erdos_82_R1_H2_R2
