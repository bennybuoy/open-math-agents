import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H3_R1

/-- Double counting in a bipartite graph. Every left vertex has a neighbor,
and no two left vertices have the same singleton neighborhood. -/
def H1 : Prop :=
  ∀ (m : ℕ) (L R : Finset (Fin m)) (E : Fin m → Fin m → Prop),
    (∀ x ∈ L, ∃ a ∈ R, E x a) →
    (∀ a ∈ R, (L.filter (fun x => ∀ b ∈ R, E x b → b = a)).card ≤ 1) →
    2 * L.card ≤ R.card + ∑ a ∈ R, (L.filter (fun x => E x a)).card

/-- Augmentation in the remaining dense cuts. The small side dominates
the outside and satisfies Hall expansion on every open neighborhood. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    10 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    (∀ A B : Finset (Fin (n + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n + 1 - B.card) < Erdos151.H (n + 1)) →
    (∃ T : Finset (Finset (Fin (n + 1))), T.Nonempty ∧
      (∀ t ∈ T, G.IsNClique 3 t) ∧
      let edges := fun t : Finset (Fin (n + 1)) => t.sym2.filter (fun e => ¬ e.IsDiag)
      (∀ S ⊆ T.biUnion edges, S.card ≤ (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∀ S ⊂ T.biUnion edges, S.Nonempty →
        S.card < (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∃ e ∈ T.biUnion edges, 4 ≤ (T.filter (fun t => e ∈ edges t)).card)) →
    ∀ A : Finset (Fin (n + 1)), G.IsCliqueTransversal Aᶜ →
    A.card < Erdos151.H (n + 1) →
    (∀ v (X : Finset (Fin (n + 1))), X ⊆ Aᶜ → (∀ x ∈ X, G.Adj v x) →
      X.card ≤ (A.filter (fun a => ∃ x ∈ X, G.Adj x a)).card) →
    2 * Aᶜ.card ≤ A.card + ∑ a ∈ A, (Aᶜ.filter (G.Adj a)).card →
    ∃ B : Finset (Fin (n + 1)), G.IsCliqueTransversal Bᶜ ∧ A.card < B.card

section Proof

private lemma expansion {m : ℕ} (G : SimpleGraph (Fin m)) (A : Finset (Fin m))
    (ha : G.IsCliqueTransversal Aᶜ)
    (hmax : ∀ B : Finset (Fin m), G.IsCliqueTransversal Bᶜ → B.card ≤ A.card)
    (v : Fin m) (X : Finset (Fin m)) (hx : X ⊆ Aᶜ) (hn : ∀ x ∈ X, G.Adj v x) :
    X.card ≤ (A.filter (fun a => ∃ x ∈ X, G.Adj x a)).card := by
  let D := A.filter (fun a => ∃ x ∈ X, G.Adj x a)
  have hd : D ⊆ A := filter_subset _ _
  have good : G.IsCliqueTransversal (X ∪ (A \ D))ᶜ := by
    intro t ht
    by_contra! h
    have sub (x : Fin m) (hxt : x ∈ t) : x ∈ X ∨ x ∈ A \ D :=
      mem_union.mp (by simpa only [mem_compl, not_not] using h x hxt)
    obtain ⟨x, hxt, hxa⟩ := ha t ht
    have hxx := (sub x hxt).resolve_right
      (fun hh => mem_compl.mp hxa (mem_sdiff.mp hh).1)
    have allX (y : Fin m) (hyt : y ∈ t) : y ∈ X := by
      rcases sub y hyt with hy | hy
      · exact hy
      obtain ⟨hya, hyd⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := fun he => mem_compl.mp hxa (he.symm ▸ hya)
      exact (hyd (mem_filter.mpr ⟨hya, x, hxx, ht.1.1 hxt hyt ne⟩)).elim
    have hc : G.IsClique (↑(insert v t) : Set (Fin m)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun y hy _ => hn y (allX y hy))
    have hv := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hn v (allX v hv))
  have dis : Disjoint X (A \ D) :=
    disjoint_left.mpr fun _ h1 h2 => mem_compl.mp (hx h1) (mem_sdiff.mp h2).1
  have h := hmax _ good
  rw [card_union_of_disjoint dis, card_sdiff_of_subset hd] at h
  change X.card ≤ D.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2_H2_R1.H3 := by
  intro count aug n G hk hj hf hdeg hbad hg ht
  let C := univ.filter (fun A : Finset (Fin (n + 1)) => G.IsCliqueTransversal Aᶜ)
  have he : ∅ ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro t h
    obtain ⟨x, -, hx, -, -⟩ := one_lt_card_iff.mp h.2
    exact ⟨x, hx, by simp⟩
  obtain ⟨A, ha, hm⟩ := exists_max_image C card ⟨∅, he⟩
  have safe := (mem_filter.mp ha).2
  have mx (B : Finset (Fin (n + 1))) (hb : G.IsCliqueTransversal Bᶜ) :=
    hm B (mem_filter.mpr ⟨mem_univ _, hb⟩)
  by_cases big : Erdos151.H (n + 1) ≤ A.card
  · refine (csInf_le' (show Aᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
      from ⟨Aᶜ, safe, rfl⟩)).trans ?_
    rw [card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left big _
  have hall := expansion G A safe mx
  have dom (x : Fin (n + 1)) (hx : x ∈ Aᶜ) : ∃ a ∈ A, G.Adj a x := by
    by_contra! no
    have good : G.IsCliqueTransversal (insert x A)ᶜ := by
      intro t h
      obtain ⟨y, hy, hya⟩ := safe t h
      by_cases ne : y = x
      · subst y
        obtain ⟨u, w, hu, hw, huw⟩ := one_lt_card_iff.mp h.2
        have other : ∃ z ∈ t, z ≠ x := by
          by_cases e : u = x
          · exact ⟨w, hw, fun heq => huw (e.trans heq.symm)⟩
          exact ⟨u, hu, e⟩
        obtain ⟨z, hz, hne⟩ := other
        exact ⟨z, hz, mem_compl.mpr (fun hz' =>
          no z ((mem_insert.mp hz').resolve_left hne) (h.1.1 hz hy hne))⟩
      exact ⟨y, hy, by simp [ne, mem_compl.mp hya]⟩
    have h := mx _ good
    rw [card_insert_of_notMem (mem_compl.mp hx)] at h
    omega
  have cut := count (n + 1) Aᶜ A (fun x a => G.Adj a x) dom
  have bound : 2 * Aᶜ.card ≤ A.card + ∑ a ∈ A, (Aᶜ.filter (G.Adj a)).card := by
    apply cut
    intro a ha'
    let X := Aᶜ.filter (fun x => ∀ b ∈ A, G.Adj b x → b = a)
    have hn (x : Fin (n + 1)) (hx : x ∈ X) : G.Adj a x := by
      obtain ⟨ho, hp⟩ := mem_filter.mp hx
      obtain ⟨b, hb, he'⟩ := dom x ho
      rwa [← hp b hb he']
    refine (hall a X (filter_subset _ _) hn).trans ?_
    apply card_le_one.mpr
    intro b hb c hc
    obtain ⟨hb', x, hx, hxb⟩ := mem_filter.mp hb
    obtain ⟨hc', y, hy, hyc⟩ := mem_filter.mp hc
    exact ((mem_filter.mp hx).2 b hb' hxb.symm).trans
      ((mem_filter.mp hy).2 c hc' hyc.symm).symm
  obtain ⟨B, hb, hlt⟩ := aug n G hk hj hf hdeg hbad hg ht A safe (lt_of_not_ge big) hall bound
  exact (hlt.not_ge (mx B hb)).elim

end Proof

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H3_R1
