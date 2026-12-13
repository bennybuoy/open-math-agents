import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R3

/-- Local geometry of at most three triangles. Three distinct pairwise
shared edges on distinct triangles would force a four-clique. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (T : Finset (Finset (Fin m))),
    G.CliqueFree 4 → (∀ t ∈ T, G.IsNClique 3 t) →
    let E := fun t : Finset (Fin m) => t.sym2.filter (fun e => ¬ e.IsDiag)
  (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E i,
    x ∈ E j → y ∈ E j → x = y) ∧
  (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → j ≠ k → k ≠ i →
    ∀ x ∈ E i, ∀ y ∈ E j, ∀ z ∈ E k,
    x ∈ E j → y ∈ E k → z ∈ E i → x = y ∨ y = z ∨ z = x)

/-- The regular bipartite case of Hall's theorem. -/
def H2 : Prop :=
  ∀ (ι α : Type) [DecidableEq α] (T : Finset ι) (E : ι → Finset α),
    (∀ i ∈ T, (E i).card = 3) →
    (∀ x ∈ T.biUnion E, (T.filter (fun i => x ∈ E i)).card = 3) →
    Nonempty α →
    ∃ f : ι → α, Set.InjOn f ↑T ∧ (∀ i ∈ T, f i ∈ E i) ∧ T.image f = T.biUnion E

/-- Contract a perfect matching. Every nonempty successor-closed set
contains a directed even cycle, encoded by its two alternating halves.
The successor maps need only witness one outgoing arc into the other half.
This is the structural obstruction related to det-extremality in
Choi, Kwon and Park (arXiv:2609.33902, Lemma 5.5). -/
def H3 : Prop :=
  ∀ (ι α : Type) [DecidableEq α] (T : Finset ι) (E : ι → Finset α),
    (∀ i ∈ T, (E i).card = 3) →
    (∀ x ∈ T.biUnion E, (T.filter (fun i => x ∈ E i)).card = 3) →
    ((∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E i,
    x ∈ E j → y ∈ E j → x = y) ∧
  (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → j ≠ k → k ≠ i →
    ∀ x ∈ E i, ∀ y ∈ E j, ∀ z ∈ E k,
    x ∈ E j → y ∈ E k → z ∈ E i → x = y ∨ y = z ∨ z = x)) →
    ∀ f : ι → α, Set.InjOn f ↑T → (∀ i ∈ T, f i ∈ E i) → T.image f = T.biUnion E →
    ∀ U ⊆ T, U.Nonempty →
    (∀ i ∈ U, ∀ j ∈ T, f j ∈ E i → j ∈ U) →
    ∃ A ⊆ U, ∃ B ⊆ U, A.Nonempty ∧ Disjoint A B ∧
      (∀ i ∈ A, ∃ j ∈ B, f j ∈ E i) ∧ (∀ i ∈ B, ∃ j ∈ A, f j ∈ E i)

section Proof

private lemma triangle_edge_count {m : ℕ} {G : SimpleGraph (Fin m)}
    {t : Finset (Fin m)} (ht : G.IsNClique 3 t) :
    (t.sym2.filter (fun e => ¬ e.IsDiag)).card = 3 := by
  have hd : t.sym2.filter Sym2.IsDiag = t.image (fun x => s(x, x)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨a, ha, h | h⟩
        · exact ⟨⟨h.1 ▸ ha, h.2 ▸ ha⟩, h.1.symm.trans h.2⟩
        · exact ⟨⟨h.2 ▸ ha, h.1 ▸ ha⟩, h.2.symm.trans h.1⟩
  have hinj : Function.Injective (fun x : Fin m => s(x, x)) :=
    fun _ _ h => (Sym2.eq_iff.mp h).elim And.left And.left
  have htotal : t.sym2.card = 6 := by
    rw [card_sym2, ht.2]
    decide
  have hparts := card_filter_add_card_filter_not (s := t.sym2) Sym2.IsDiag
  rw [hd, card_image_of_injective _ hinj, ht.2, htotal] at hparts
  omega

private lemma propagate {ι α : Type} (T : Finset ι) (E : ι → Finset α)
    (f : ι → α)
    (cycles : ∀ U ⊆ T, U.Nonempty →
      (∀ i ∈ U, ∀ j ∈ T, f j ∈ E i → j ∈ U) →
      ∃ A ⊆ U, ∃ B ⊆ U, A.Nonempty ∧ Disjoint A B ∧
        (∀ i ∈ A, ∃ j ∈ B, f j ∈ E i) ∧ (∀ i ∈ B, ∃ j ∈ A, f j ∈ E i)) :
    ∃ c : ι → Bool, ∀ i ∈ T, ∃ j ∈ T, f j ∈ E i ∧ c i ≠ c j := by
  let good (S : Finset ι) := ∃ c : ι → Bool, ∀ i ∈ S, ∃ j ∈ S, f j ∈ E i ∧ c i ≠ c j
  have hn : (T.powerset.filter good).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ⟨fun _ => false, by simp⟩⟩⟩
  obtain ⟨S, hs, hmax⟩ := exists_max_image _ Finset.card hn
  obtain ⟨hst, c, hc⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hst
  have grow (D : Finset ι) (hd : D ⊆ T \ S) (hne : D.Nonempty)
      (d : ι → Bool) (step : ∀ i ∈ D, ∃ j ∈ S ∪ D, f j ∈ E i ∧
        d i ≠ (if j ∈ S then c j else d j)) : False := by
    have hg : good (S ∪ D) := by
      refine ⟨fun i => if i ∈ S then c i else d i, ?_⟩
      intro i hi
      by_cases h : i ∈ S
      · obtain ⟨j, hj, he, hne'⟩ := hc i h
        exact ⟨j, mem_union_left _ hj, he, by simpa [h, hj] using hne'⟩
      · obtain ⟨j, hj, he, hne'⟩ := step i ((mem_union.mp hi).resolve_left h)
        exact ⟨j, hj, he, by simpa only [if_neg h] using hne'⟩
    have le := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset sub (Subset.trans hd sdiff_subset)), hg⟩)
    obtain ⟨i, hi⟩ := hne
    exact (mem_sdiff.mp (hd hi)).2 ((eq_of_subset_of_card_le
      (show S ⊆ S ∪ D from subset_union_left) le).symm ▸
      (show i ∈ S ∪ D from mem_union_right _ hi) : i ∈ S)
  by_cases heq : S = T
  · subst S
    exact ⟨c, hc⟩
  exfalso
  have closed : ∀ i ∈ T \ S, ∀ j ∈ T, f j ∈ E i → j ∈ T \ S := by
    intro i hi j hj he
    refine mem_sdiff.mpr ⟨hj, fun h => ?_⟩
    apply grow {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (fun _ => !c j)
    intro k hk
    obtain rfl := mem_singleton.mp hk
    exact ⟨j, mem_union_left _ h, he, by simp [h]⟩
  obtain ⟨A, ha, B, hb, hna, dis, ab, ba⟩ := cycles _ sdiff_subset
    (sdiff_nonempty.mpr (fun h => heq (Subset.antisymm sub h))) closed
  apply grow (A ∪ B) (union_subset ha hb) (hna.mono subset_union_left)
    (fun i => decide (i ∈ A))
  intro i hi
  rcases mem_union.mp hi with h | h
  · obtain ⟨j, hj, he⟩ := ab i h
    exact ⟨j, mem_union_right _ (mem_union_right _ hj), he,
      by simp [h, (mem_sdiff.mp (hb hj)).2, disjoint_left.mp dis.symm hj]⟩
  · obtain ⟨j, hj, he⟩ := ba i h
    exact ⟨j, mem_union_right _ (mem_union_left _ hj), he,
      by simp [hj, (mem_sdiff.mp (ha hj)).2, disjoint_left.mp dis.symm h]⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R2_H2_R1.H2 := by
  intro geom hall cycle m G T free tri E reg
  by_cases ht : T.Nonempty
  · obtain ⟨t, h⟩ := ht
    have three : ∀ i ∈ T, (E i).card = 3 := fun i hi => triangle_edge_count (tri i hi)
    obtain ⟨x, _⟩ := card_pos.mp (show 0 < (E t).card by rw [three t h]; decide)
    obtain ⟨f, inj, inc, sur⟩ := hall _ _ T E three reg ⟨x⟩
    obtain ⟨c, hc⟩ := propagate T E f
      (cycle _ _ T E three reg (geom m G T free tri) f inj inc sur)
    let d := fun e => decide (∃ i ∈ T, f i = e ∧ c i = true)
    have agree (i : Finset (Fin m)) (hi : i ∈ T) : d (f i) = c i := by
      apply Bool.eq_iff_iff.mpr
      simp only [d, decide_eq_true_eq]
      exact ⟨fun ⟨j, hj, eq, hjc⟩ => inj hj hi eq ▸ hjc, fun h => ⟨i, hi, rfl, h⟩⟩
    refine ⟨d, fun i hi => ?_⟩
    obtain ⟨j, hj, he, ne⟩ := hc i hi
    rw [← agree i hi, ← agree j hj] at ne
    cases a : d (f i) <;> cases b : d (f j) <;> simp [a, b] at ne
    · exact ⟨⟨_, he, b⟩, ⟨_, inc i hi, a⟩⟩
    · exact ⟨⟨_, inc i hi, a⟩, ⟨_, he, b⟩⟩
  · exact ⟨fun _ => false, fun i hi => (ht ⟨i, hi⟩).elim⟩

end Proof

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R3
