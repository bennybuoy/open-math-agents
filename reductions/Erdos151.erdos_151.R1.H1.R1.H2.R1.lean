import OMAReductions.R_Erdos151_erdos_151_R1_H1_R1

/-!
For each vertex x outside a largest clique-avoiding set S, choose any
subset of S whose removal permits adding x. Even with these choices
made independently, every independent family of entrants has distinct
representatives among the vertices they displace. Indeed, no clique
can contain two entrants, so their individual repairs work simultaneously.
-/

namespace OMA.R_Erdos151_erdos_151_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- The finite marriage lemma for the displacement sets. -/
def H1 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)) (D : I → Finset (Fin n)),
    (∀ J : Finset I, J.card ≤ (J.biUnion D).card) →
    ∃ f : I → Fin n, Function.Injective f ∧ ∀ x, f x ∈ D x

lemma marriage : H1 := by
  intro n I D
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp

/-- The remaining graphs have a small clique-avoiding set satisfying
all simultaneous independent exchange tests. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    13 ≤ Erdos151.H (n + 1) →
    Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ A B : Finset (Fin (n + 1)), A ∪ B = univ → A.card < n + 1 →
      B.card < n + 1 →
      (A ∩ B).card ≤ min (Erdos151.H (A \ B).card) (Erdos151.H (B \ A).card) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, G.Adj x y) →
    ∀ S : Finset (Fin (n + 1)), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) →
    S.card < Erdos151.H (n + 1) →
    (∀ (I : Finset (Fin (n + 1))), Disjoint I S → G.IsIndepSet I →
    ∀ D : I → Finset (Fin (n + 1)), (∀ x, D x ⊆ S) →
      (∀ x : I, ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ insert x.val (S \ D x)) →
      ∃ f : I → Fin (n + 1), Function.Injective f ∧ ∀ x, f x ∈ D x) →
    ∃ T : Finset (Fin (n + 1)), S.card < T.card ∧ ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ T

lemma exchange_of_largest (hall : H1) {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hs : (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S))
    (largest : ∀ T, (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ T) → T.card ≤ S.card) :
    ∀ (I : Finset (Fin n)), Disjoint I S → G.IsIndepSet I →
    ∀ D : I → Finset (Fin n), (∀ x, D x ⊆ S) →
      (∀ x : I, ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ insert x.val (S \ D x)) →
      ∃ f : I → Fin n, Function.Injective f ∧ ∀ x, f x ∈ D x := by
  intro I dis ind D sub repair
  apply hall n I D
  intro J
  let U := J.map (Function.Embedding.subtype (fun x => x ∈ I))
  let R := J.biUnion D
  have ui : U ⊆ I := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact a.property
  have rs : R ⊆ S := biUnion_subset.mpr fun x _ => sub x
  have good : (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ (U ∪ (S \ R))) := by
    intro t ht h
    by_cases htu : ∃ x ∈ t, x ∈ U
    · obtain ⟨x, hx, hu⟩ := htu
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      apply repair a t ht
      intro y hy
      by_cases he : y = a.val
      · exact mem_insert.mpr (.inl he)
      apply mem_insert_of_mem
      rcases mem_union.mp (h hy) with hU | hR
      · exact (ind (ui hU) a.property he (ht.1.1 hy hx he)).elim
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hR).1, fun hd =>
          (mem_sdiff.mp hR).2 (mem_biUnion.mpr ⟨a, ha, hd⟩)⟩
    · apply hs t ht
      intro x hx
      rcases mem_union.mp (h hx) with hu | hr
      · exact (htu ⟨x, hx, hu⟩).elim
      · exact (mem_sdiff.mp hr).1
  have bound := largest _ good
  have hd : Disjoint U (S \ R) := dis.mono ui sdiff_subset
  rw [card_union_of_disjoint hd, show U.card = J.card from card_map _] at bound
  have cnt := card_sdiff_add_card_eq_card rs
  change J.card ≤ R.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1_H1_R1.H2 := by
  intro hall core n G hk jump cf deg hit sep
  let A := (univ : Finset (Finset (Fin (n + 1)))).filter (fun S => ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S)
  have empty : (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ ∅) := by
    intro t ht h
    have h0 := card_le_card h
    have := ht.2
    rw [card_empty] at h0
    omega
  have ne : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  obtain ⟨S, hS, hm⟩ := exists_max_image A Finset.card ne
  have hs : (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) := (mem_filter.mp hS).2
  by_cases small : S.card < Erdos151.H (n + 1)
  · obtain ⟨T, lt, ht⟩ := core n G hk jump cf deg hit sep S hs small (
      exchange_of_largest hall G S hs fun T ht => hm T (mem_filter.mpr ⟨mem_univ _, ht⟩))
    exact (lt.not_ge (hm T (mem_filter.mpr ⟨mem_univ _, ht⟩))).elim
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    by_contra! h
    exact hs t ht fun x hx => by simpa using h x hx
  have h := csInf_le' (show Sᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Sᶜ, hT, rfl⟩)
  change cliqueTransversalNumber G ≤ Sᶜ.card at h
  rw [card_compl, Fintype.card_fin] at h
  exact h.trans (Nat.sub_le_sub_left (le_of_not_gt small) _)

end OMA.R_Erdos151_erdos_151_R1_H1_R1_H2_R1
