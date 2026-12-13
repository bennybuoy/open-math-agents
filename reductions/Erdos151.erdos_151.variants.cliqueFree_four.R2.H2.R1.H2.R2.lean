import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1

/-! Extract a minimal obstruction to coloring the edges without monochromatic triangles. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1_H2_R2

/-- The colorable case can use the triangle-free graph consisting of red edges
and all edges outside triangles. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ R : Finset (Sym2 (Fin n)),
      ∀ u ∈ (univ.filter (fun t : Finset (Sym2 (Fin n)) =>
      ∃ x y z : Fin n,
      G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x,y), s(x,z), s(y,z)})),
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Only graphs supporting a critical family remain. Every edge in the
family is shared and some edge occurs at least three times within it. -/
def H2 : Prop :=
  ∀ (n : ℕ), 11 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    ∀ T : Finset (Finset (Sym2 (Fin n))), (∀ t ∈ T, ∃ x y z : Fin n,
      G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x,y), s(x,z), s(y,z)}) →
    ¬ (∃ R : Finset (Sym2 (Fin n)), ∀ u ∈ T,
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R)) →
    (∀ t ∈ T, (∃ R : Finset (Sym2 (Fin n)), ∀ u ∈ (T.erase t),
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R))) →
    (∀ t ∈ T, ∀ e ∈ t, ∃ u ∈ T, u ≠ t ∧ e ∈ u) →
    (∃ e, 3 ≤ (T.filter fun t => e ∈ t).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

lemma shared {α : Type} [DecidableEq α] (T : Finset (Finset α))
    (bad : ¬ (∃ R : Finset α, ∀ u ∈ T,
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R)))
    (crit : ∀ t ∈ T, (∃ R : Finset α, ∀ u ∈ (T.erase t),
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R)))
    (t : Finset α) (ht : t ∈ T) (size : t.card = 3) (e : α) (he : e ∈ t) :
    ∃ u ∈ T, u ≠ t ∧ e ∈ u := by
  by_contra! alone
  obtain ⟨R,hR⟩ := crit t ht
  obtain ⟨f,hf,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({e} : Finset α).card < t.card by simp [size])
  simp only [mem_singleton] at hne
  let S := if f ∈ R then R.erase e else insert e R
  apply bad
  refine ⟨S,?_⟩
  intro u hu
  by_cases h : u = t
  · subst u
    by_cases hr : f ∈ R
    · exact ⟨⟨f,hf,by simp [S,hr,hne]⟩,⟨e,he,by simp [S,hr]⟩⟩
    · exact ⟨⟨e,he,by simp [S,hr]⟩,⟨f,hf,by simp [S,hr,hne]⟩⟩
  · obtain ⟨⟨x,hx,hxr⟩,⟨y,hy,hyr⟩⟩ := hR u (mem_erase.mpr ⟨h,hu⟩)
    have hx' : x ≠ e := fun eq => alone u hu h (eq ▸ hx)
    have hy' : y ≠ e := fun eq => alone u hu h (eq ▸ hy)
    refine ⟨⟨x,hx,?_⟩,⟨y,hy,?_⟩⟩ <;> by_cases hr : f ∈ R <;>
      simp [S,hr,hx',hy',hxr,hyr]

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1.H2 := by
  intro easy hard n hn G hG hd _
  let A := univ.filter (fun t : Finset (Sym2 (Fin n)) =>
      ∃ x y z : Fin n,
      G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x,y), s(x,z), s(y,z)})
  by_cases ha : (∃ R : Finset (Sym2 (Fin n)), ∀ u ∈ A,
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R))
  · exact easy n G ha
  let B := A.powerset.filter (fun T : Finset (Finset (Sym2 (Fin n))) =>
    ¬ (∃ R : Finset (Sym2 (Fin n)), ∀ u ∈ T,
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R)))
  have hab : A ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image B card ⟨A,hab⟩
  obtain ⟨hs,bad⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  have tri (t : Finset (Sym2 (Fin n))) (h : t ∈ T) : ∃ x y z : Fin n,
      G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x,y), s(x,z), s(y,z)} :=
    (mem_filter.mp (sub h)).2
  have size (t : Finset (Sym2 (Fin n))) (h : t ∈ T) : t.card = 3 := by
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := tri t h
    refine card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩ <;> simp [hxy.ne,hxz.ne,hyz.ne]
  have crit (t : Finset (Sym2 (Fin n))) (h : t ∈ T) : (∃ R : Finset (Sym2 (Fin n)), ∀ u ∈ (T.erase t),
      (∃ x ∈ u, x ∈ R) ∧ (∃ y ∈ u, y ∉ R)) := by
    by_contra hb
    exact (card_erase_lt_of_mem h).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset t T).trans sub),hb⟩))
  apply hard n hn G hG hd T tri bad crit (fun t h => shared T bad crit t h (size t h))
  by_contra! low
  exact bad (OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2.red_blue T id size
    (fun e => Nat.le_of_lt_succ (low e)))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1_H2_R2
