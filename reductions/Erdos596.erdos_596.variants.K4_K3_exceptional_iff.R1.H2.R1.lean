import OMAReductions.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1

/-!
# Covering the edges of large codegree

Only edges in more than continuum many triangles need to be covered. The covering
graphs may overlap and may themselves contain triangles, provided each of their
edges lies in at most continuum many of them. The uncovered remainder satisfies
the same bound automatically. Apply the parent's coding argument separately in
each piece, then flatten the palettes.

H1 is the elementary refinement step (assign each edge its least covering index).
H2 is the remaining open covering problem.
-/

namespace OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1_H2_R1

open SimpleGraph

/-- A countable cover by triangle-free graphs admits a disjoint refinement. -/
def H1 : Prop :=
  ∀ (W : Type) (G : SimpleGraph W) (C : ℕ → SimpleGraph W),
    (∀ a b, G.Adj a b → ∃ i, (C i).Adj a b) →
    (∀ i, (completeGraph (Fin 3)).Free (C i)) →
    ∃ d : ℕ → SimpleGraph W, G.IsEdgeColouring d ∧ ∀ j, (completeGraph (Fin 3)).Free (d j)

/-- Cover just the large-codegree edges by graphs of bounded codegree.
The bound is measured inside each covering graph. -/
def H2 : Prop :=
  ∀ (W : Type) (G : SimpleGraph W), (completeGraph (Fin 4)).Free G →
    ∃ C : ℕ → SimpleGraph W,
      (∀ a b, G.Adj a b →
        ¬ Nonempty ({w : W | G.Adj a w ∧ G.Adj b w} ↪ (ℕ → Bool)) →
        ∃ i, (C i).Adj a b) ∧
      ∀ i a b, (C i).Adj a b →
        Nonempty ({w : W | (C i).Adj a w ∧ (C i).Adj b w} ↪ (ℕ → Bool))

theorem main : H1 → H2 → OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1.H2 := by
  classical
  intro refineCover cover W G _ hfree
  obtain ⟨C, hcov, hlow⟩ := cover W G hfree
  let R : SimpleGraph W :=
    { Adj := fun a b => G.Adj a b ∧ ∀ i, ¬ (C i).Adj a b
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun i e => h.2 i e.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have remLow : ∀ a b, R.Adj a b →
      Nonempty ({w : W | R.Adj a w ∧ R.Adj b w} ↪ (ℕ → Bool)) := by
    intro a b hab
    have small : Nonempty ({w : W | G.Adj a w ∧ G.Adj b w} ↪ (ℕ → Bool)) := by
      by_contra big
      obtain ⟨i, hi⟩ := hcov a b hab.1 big
      exact hab.2 i hi
    let inc : {w : W | R.Adj a w ∧ R.Adj b w} ↪ {w : W | G.Adj a w ∧ G.Adj b w} :=
      ⟨fun w => ⟨w.val, w.property.1.1, w.property.2.1⟩,
        fun _ _ h => Subtype.ext (congrArg (fun z : {w : W | G.Adj a w ∧ G.Adj b w} => z.val) h)⟩
    exact ⟨inc.trans small.some⟩
  let P : ℕ → SimpleGraph W := fun n => Nat.casesOn n R C
  have low : ∀ i a b, (P i).Adj a b →
      Nonempty ({w : W | (P i).Adj a w ∧ (P i).Adj b w} ↪ (ℕ → Bool)) := by
    intro i
    cases i with
    | zero => exact remLow
    | succ n => exact hlow n
  have allEdges : ∀ a b, G.Adj a b → ∃ i, (P i).Adj a b := by
    intro a b hab
    by_cases h : ∃ n, (C n).Adj a b
    · obtain ⟨n, hn⟩ := h
      exact ⟨n + 1, hn⟩
    · exact ⟨0, hab, fun i hi => h ⟨i, hi⟩⟩
  choose d hd hf using fun i =>
    OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1.low_codegree_escape (P i) (low i)
  apply refineCover W G (fun k => d (Nat.unpair k).1 (Nat.unpair k).2) _ (fun k => hf _ _)
  intro a b hab
  obtain ⟨i, hi⟩ := allEdges a b hab
  rw [(hd i).1, iSup_adj] at hi
  obtain ⟨j, hj⟩ := hi
  exact ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using hj⟩

end OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R1_H2_R1
