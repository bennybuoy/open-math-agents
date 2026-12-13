import OMAReductions.R_Erdos642_erdos_642_R2

namespace OMA.R_Erdos642_erdos_642_R2_H2_R2

/-- The elementary maximum cut bound, obtainable by averaging over colourings. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ b : Fin n → Bool,
    G.edgeSet.ncard ≤ 2 * ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ (Finset.univ : Finset (Fin n)) ∧ y ∈ (Finset.univ : Finset (Fin n)) ∧ b x ≠ b y, by grind⟩} : Set _).ncard

/-- Seek a cycle spanning twice its length in crossing edges only in a
minimal dense bipartite core. In particular deleting any nonempty set of
vertices from the core loses more than C times that many edges. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (b : Fin n → Bool)
    (S : Finset (Fin n)),
    C * S.card < ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ S ∧ y ∈ S ∧ b x ≠ b y, by grind⟩} : Set _).ncard →
    (∀ T : Finset (Fin n), T ⊂ S → ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ T ∧ y ∈ T ∧ b x ≠ b y, by grind⟩} : Set _).ncard ≤ C * T.card) →
    ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.support.toFinset ⊆ S ∧
      (∀ e ∈ p.edges, e.lift ⟨fun x y => b x ≠ b y, by grind⟩) ∧
      2 * p.length ≤ ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ p.support.toFinset ∧ y ∈ p.support.toFinset ∧ b x ≠ b y, by grind⟩} : Set _).ncard

/-- Count the crossing edges on a walk by separating walk edges from chords. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (b : Fin n → Bool)
    (v : Fin n) (p : G.Walk v v),
    ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ p.support.toFinset ∧ y ∈ p.support.toFinset ∧ b x ≠ b y, by grind⟩} : Set _).ncard ≤
      p.length + {e : Sym2 (Fin n) | p.IsChord e}.ncard

theorem main : H1 → H2 → H3 → OMA.R_Erdos642_erdos_642_R2.H2 := by
  classical
  rintro cut ⟨C, core⟩ count
  refine ⟨2 * C, fun n => ?_⟩
  obtain ⟨G, good, hmax⟩ := Erdos642.exists_maxEdges n
  obtain ⟨b, hb⟩ := cut n G
  rw [← hmax, mul_assoc]
  apply hb.trans
  apply Nat.mul_le_mul_left
  by_contra! hd
  let F := Finset.univ.filter fun S : Finset (Fin n) =>
    C * S.card < ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ S ∧ y ∈ S ∧ b x ≠ b y, by grind⟩} : Set _).ncard
  have hf : F.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hd
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image F Finset.card hf
  have small : ∀ T : Finset (Fin n), T ⊂ S →
      ({e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ e.lift ⟨fun x y => x ∈ T ∧ y ∈ T ∧ b x ≠ b y, by grind⟩} : Set _).ncard ≤ C * T.card := by
    intro T ht
    by_contra! h
    exact (Finset.card_lt_card ht).not_ge
      (hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  obtain ⟨v, p, hp, _, _, many⟩ :=
    core n G b S (Finset.mem_filter.mp hs).2 small
  have upper := many.trans (count n G b v p)
  have few := good v p hp
  omega

end OMA.R_Erdos642_erdos_642_R2_H2_R2
