import OMAReductions.R_Erdos82_erdos_82_R2_H2_R2

open SimpleGraph

namespace OMA.Split82

variable {n : ℕ}

def Good (R : Fin n → Fin n → Prop) (U C : Finset (Fin n)) : Prop :=
  C ⊆ U ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y

lemma joinSets {R : Fin n → Fin n → Prop} (sym : ∀ x y, R x y → R y x)
    {U A B C D : Finset (Fin n)} (a : A ⊆ U) (b : B ⊆ U)
    (c : Good R A C) (d : Good R B D) (cross : ∀ x ∈ A, ∀ y ∈ B, R x y) :
    Good R U (C ∪ D) := by
  refine ⟨Finset.union_subset (c.1.trans a) (d.1.trans b), ?_⟩
  intro x hx y hy ne
  rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with k | k
  · exact c.2 x h y k ne
  · exact cross x (c.1 h) y (d.1 k)
  · exact sym _ _ (cross y (c.1 k) x (d.1 h))
  · exact d.2 x h y k ne

lemma larger {R : Fin n → Fin n → Prop} {U A B C D : Finset (Fin n)}
    (a : A ⊆ U) (b : B ⊆ U) (c : Good R A C) (d : Good R B D) :
    ∃ E, Good R U E ∧ C.card ≤ E.card ∧ D.card ≤ E.card := by
  rcases le_total C.card D.card with h | h
  · exact ⟨D, ⟨d.1.trans b, d.2⟩, h, le_rfl⟩
  · exact ⟨C, ⟨c.1.trans a, c.2⟩, le_rfl, h⟩

lemma counts {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G = ⊤ ∨ G = ⊥) : ∃ k, ∀ v, Nat.card (G.neighborSet v) = k := by
  classical
  rcases h with rfl | rfl
  · refine ⟨Fintype.card V - 1, fun v => ?_⟩
    have e := complete_graph_degree v
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at e
    exact e
  · refine ⟨0, fun v => ?_⟩
    have e := bot_degree v
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at e
    exact e

lemma degreeCount {V : Type} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = Nat.card (G.neighborSet v) := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]

end OMA.Split82

open OMA.Split82

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2_H2_R2.H1 := by
  classical
  intro t n hn G split
  let N := fun x y => ¬ G.Adj x y
  have tree (k : ℕ) (U : Finset (Fin n))
      (size : 2 ^ (2 * t ^ 2 + t * k) ≤ U.card) :
      ∃ C I, Good G.Adj U C ∧ Good N U I ∧ 2 ^ k ≤ C.card * I.card := by
    induction k generalizing U with
    | zero =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) size)
      exact ⟨{x}, {x}, by simp [Good, hx], by simp [Good, hx], by simp⟩
    | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc, pow_add _ _ t, mul_comm] at size
      have big : 2 ^ (2 * t ^ 2) ≤ U.card := by
        apply le_trans _ size
        rw [mul_comm, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨A,B,a,b,dis,sA,sB,cross⟩ := split U big
      obtain ⟨C,I,c,i,p⟩ := ih A (Nat.le_of_mul_le_mul_left (size.trans sA) (by positivity))
      obtain ⟨D,J,d,j,q⟩ := ih B (Nat.le_of_mul_le_mul_left (size.trans sB) (by positivity))
      rw [pow_succ, mul_two]
      rcases cross with e | e
      · obtain ⟨L,l,u,v⟩ := larger a b i j
        refine ⟨C ∪ D,L,joinSets (fun _ _ h => h.symm) a b c d e,l,?_⟩
        rw [Finset.card_union_of_disjoint (Disjoint.mono c.1 d.1 dis), add_mul]
        exact Nat.add_le_add (p.trans (Nat.mul_le_mul_left _ u)) (q.trans (Nat.mul_le_mul_left _ v))
      · obtain ⟨L,l,u,v⟩ := larger a b c d
        refine ⟨L,I ∪ J,l,joinSets (fun _ _ h g => h g.symm) a b i j e,?_⟩
        rw [Finset.card_union_of_disjoint (Disjoint.mono i.1 j.1 dis), mul_add]
        exact Nat.add_le_add (p.trans (Nat.mul_le_mul_right _ u)) (q.trans (Nat.mul_le_mul_right _ v))
  obtain ⟨C,I,c,i,p⟩ := tree (t+t) Finset.univ (by
    rw [Finset.card_univ, Fintype.card_fin, show 2*t^2+t*(t+t) = 4*t^2 by ring]
    exact hn)
  rw [pow_add] at p
  have finish (S : Finset (Fin n)) (s : 2 ^ t ≤ S.card)
      (h : G.induce (S : Set (Fin n)) = ⊤ ∨ G.induce (S : Set (Fin n)) = ⊥) :
      ∃ T : Subgraph G, Erdos82.IsRegularInduced T ∧ 2 ^ t ≤ T.verts.ncard := by
    refine ⟨(⊤ : G.Subgraph).induce (S : Set (Fin n)), ⟨?_, ?_⟩, ?_⟩
    · exact (Subgraph.isInduced_iff_exists_eq_induce_top _).mpr ⟨_, rfl⟩
    · let T := (⊤ : G.Subgraph).induce (S : Set (Fin n))
      have he : T.coe = ⊤ ∨ T.coe = ⊥ := by
        unfold T
        rw [← induce_eq_coe_induce_top]
        exact h
      obtain ⟨k,hk⟩ := counts T.coe he
      refine ⟨k, fun v => ?_⟩
      refine Eq.trans ?_ (hk v)
      refine @degreeCount _ _ _ ?_
    · simpa using s
  by_cases h : 2 ^ t ≤ C.card
  · apply finish C h
    left
    ext x y
    exact ⟨fun e => e.ne,
      fun ne => c.2 x x.property y y.property (fun eq => ne (Subtype.ext eq))⟩
  · apply finish I (by
      by_contra! u
      exact (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge h) u).not_ge p)
    right
    ext x y
    exact ⟨fun e => False.elim (i.2 x x.property y y.property (fun eq => e.ne (Subtype.ext eq)) e), fun e => False.elim e⟩
