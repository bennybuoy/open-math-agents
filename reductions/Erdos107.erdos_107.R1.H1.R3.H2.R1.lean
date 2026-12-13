import OMAReductions.R_Erdos107_erdos_107_R1_H1_R3

/-!
A mutation leaves three overlapping deletion faces. If any face extends
outside the old support, we immediately have a new polygon. Thus the only
geometric case left is a single configuration with three blocked faces.
The search there uses only the link of one vertex. The five-point counting
proof below is adapted from the parent reduction's private pentad_even.
-/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R3_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (N : ℕ) (w : Finset (Fin N) → ZMod 2) (S : Finset (Fin N)) (p : Fin N),
    p ∈ S → (∀ Q ⊆ S, Q.card = 4 → p ∈ Q → ∑ U ∈ Q.powersetCard 3, w U = 0) →
    ∀ Q ⊆ S, Q.card = 4 → ∑ U ∈ Q.powersetCard 3, w U = 0

/-- A link clique in a configuration with three blocked deletion faces. -/
def H2 : Prop :=
  ∀n:ℕ, 4≤n →
  let N:=2^(n-2)+1
  ∀x:Fin N→ℝ,
  let Trip := {S : Finset (Fin N) // S.card=3}
  let det := fun (z:Fin N→ℝ) (s:Trip) =>
    let e:=s.val.orderEmbOfFin s.property
    (x (e 1)-x (e 0))*(z (e 2)-z (e 0))-(z (e 1)-z (e 0))*(x (e 2)-x (e 0))
  let rep := fun (z:Fin N→ℝ) (w:Finset (Fin N)→ZMod 2) =>
    ∀s:Trip, det z s≠0 ∧ w s.val=(if 0<det z s then 1 else 0)
  let Flat := fun (w : Finset (Fin N) → ZMod 2) (S : Finset (Fin N)) =>
    ∀ Q ⊆ S, Q.card = 4 → ∑ U ∈ Q.powersetCard 3, w U = 0
  ∀ (y : Fin N → ℝ) (w : Finset (Fin N) → ZMod 2) (S : Finset (Fin N)) (T : Trip),
    StrictMono x → rep y w → S.card = n → T.val ⊆ S →
    (∀ t ∈ T.val, Flat w (S.erase t)) →
    (∀ t ∈ T.val, ∀ z : Fin N, z ∉ S → ¬ Flat w (insert z (S.erase t))) →
    ∃ (W : Finset (Fin N)) (p : Fin N), W.card = n ∧ p ∈ W ∧
      ∀ Q ⊆ W, Q.card = 4 → p ∈ Q → ∑ U ∈ Q.powersetCard 3, w U = 0

theorem pentad_even {α : Type*} [DecidableEq α] (g : Finset α→ZMod 2)
    (P : Finset α) (sz : P.card=5) :
    ∑Q∈P.powersetCard 4, ∑U∈Q.powersetCard 3, g U = 0 := by
  classical
  let A:=P.powersetCard 4
  let B:=P.powersetCard 3
  have one (Q : Finset α) (hQ : Q∈A) :
      ∑U∈Q.powersetCard 3,g U = ∑U∈B,if U⊆Q then g U else 0 := by
    have included := (mem_powersetCard.mp hQ).1
    have eq : B.filter (·⊆Q)=Q.powersetCard 3 := by
      ext U
      simp only [B,mem_filter,mem_powersetCard]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans included,h.2⟩,h.1⟩⟩
    rw [←sum_filter,eq]
  have twice (U : Finset α) (hu : U∈B) : ∑Q∈A,(if U⊆Q then g U else 0) = 0 := by
    obtain ⟨sub,three⟩ := mem_powersetCard.mp hu
    obtain ⟨a,b,diff,rest⟩ := card_eq_two.mp (show (P\U).card=2 by rw [card_sdiff_of_subset sub,sz,three])
    have am : a∈P\U := rest ▸ (by simp)
    have bm : b∈P\U := rest ▸ (by simp)
    have aa:=mem_sdiff.mp am
    have bb:=mem_sdiff.mp bm
    have forms : A.filter (U⊆·) = {insert a U,insert b U} := by
      ext Q
      simp only [mem_filter,A,mem_powersetCard,mem_insert,mem_singleton]
      constructor
      · rintro ⟨⟨qs,qc⟩,uq⟩
        obtain ⟨z,zs⟩ := card_eq_one.mp (show (Q\U).card=1 by rw [card_sdiff_of_subset uq,qc,three])
        have zm : z∈Q\U := zs ▸ mem_singleton_self z
        have zp : z∈P\U := mem_sdiff.mpr ⟨qs (mem_sdiff.mp zm).1,(mem_sdiff.mp zm).2⟩
        have back := sdiff_union_of_subset uq
        rw [zs,singleton_union] at back
        rcases (show z=a ∨ z=b by simpa [rest] using zp) with rfl|rfl
        · exact Or.inl back.symm
        · exact Or.inr back.symm
      · rintro (rfl|rfl)
        · exact ⟨⟨insert_subset aa.1 sub,by rw [card_insert_of_notMem aa.2,three]⟩,subset_insert ..⟩
        · exact ⟨⟨insert_subset bb.1 sub,by rw [card_insert_of_notMem bb.2,three]⟩,subset_insert ..⟩
    have ne : insert a U≠insert b U := fun h=>diff ((insert_inj aa.2).mp h)
    rw [←sum_filter,forms]
    simp [ne,←two_mul,show (2:ZMod 2)=0 by decide]
  change ∑Q∈A,∑U∈Q.powersetCard 3,g U=0
  calc
    _ = ∑Q∈A,∑U∈B,if U⊆Q then g U else 0 := sum_congr rfl one
    _ = ∑U∈B,∑Q∈A,if U⊆Q then g U else 0 := sum_comm
    _ = 0 := sum_eq_zero twice

theorem link_suffices : H1 := by
  intro N w S p hp link Q qs qc
  by_cases h : p ∈ Q
  · exact link Q qs qc h
  have par := pentad_even w (insert p Q) (by rw [card_insert_of_notMem h, qc])
  rw [sum_eq_single Q] at par
  · exact par
  · intro V hv ne
    obtain ⟨vs,vc⟩ := mem_powersetCard.mp hv
    apply link V (vs.trans (insert_subset hp qs)) vc
    by_contra hn
    apply ne
    apply eq_of_subset_of_card_le _ (by omega)
    intro i hi
    exact (mem_insert.mp (vs hi)).resolve_left (fun e => hn (e ▸ hi))
  · intro absent
    exact (absent (mem_powersetCard.mpr ⟨subset_insert .., qc⟩)).elim

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R3.H2 := by
  intro links blocked n hn N x Trip det rep poly a b T mono hi lo same motion old shared
  let Flat := poly
  obtain ⟨u,v,_,rv,_⟩ := motion
  obtain ⟨S,sc,sa⟩ := old
  have ts := shared S sc sa
  have transfer (Q : Finset (Fin N)) (miss : ¬ T.val ⊆ Q) :
      ∑ U ∈ Q.powersetCard 3, a U = ∑ U ∈ Q.powersetCard 3, b U := by
    apply sum_congr rfl
    intro U hu
    apply same ⟨U,(mem_powersetCard.mp hu).2⟩
    intro e
    exact miss ((congrArg Subtype.val e) ▸ (mem_powersetCard.mp hu).1)
  have faces (t : Fin N) (ht : t ∈ T.val) : Flat b (S.erase t) := by
    intro Q qs qc
    rw [← transfer Q (fun sub => notMem_erase t S (qs (sub ht)))]
    exact sa Q (qs.trans (erase_subset ..)) qc
  have newPoly : ∃ W : Finset (Fin N), W.card = n ∧ Flat b W := by
    by_cases h : ∀ t ∈ T.val, ∀ z : Fin N, z ∉ S → ¬ Flat b (insert z (S.erase t))
    · obtain ⟨W,p,wc,hp,link⟩ := blocked n hn x v b S T mono rv sc ts faces h
      exact ⟨W,wc,links N b W p hp link⟩
    push Not at h
    obtain ⟨t,ht,z,hz,good⟩ := h
    refine ⟨_,?_,good⟩
    rw [card_insert_of_notMem (fun he => hz (mem_of_mem_erase he)),card_erase_of_mem (ts ht),sc]
    omega
  obtain ⟨W,wc,wb⟩ := newPoly
  have tw : T.val ⊆ W := by
    by_contra miss
    apply miss
    apply shared W wc
    intro Q qs qc
    rw [transfer Q (fun sub => miss (sub.trans qs))]
    exact wb Q qs qc
  refine ⟨W \ T.val, sdiff_disjoint, by rw [card_sdiff_of_subset tw,wc,T.property], ?_, ?_⟩
  · intro E et ec Q qs qc
    have missing : ¬ T.val ⊆ Q := by
      intro sub
      have te : T.val ⊆ E := by
        intro i hi'
        exact (mem_union.mp (qs (sub hi'))).resolve_left (fun h => (mem_sdiff.mp h).2 hi')
      have le := card_le_card te
      rw [T.property,ec] at le
      omega
    rw [transfer Q missing]
    exact wb Q (qs.trans (union_subset sdiff_subset (et.trans tw))) qc
  rw [sdiff_union_of_subset tw]
  intro wa
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (W \ T.val).card by
    rw [card_sdiff_of_subset tw,wc,T.property]
    omega)
  obtain ⟨pw,pt⟩ := mem_sdiff.mp hp
  let Q := insert p T.val
  have qs : Q ⊆ W := insert_subset pw tw
  have qc : Q.card = 4 := by rw [show Q = insert p T.val from rfl, card_insert_of_notMem pt,T.property]
  have eq : ∑ U ∈ Q.powersetCard 3, (a U - b U) = 0 := by
    rw [sum_sub_distrib,wa Q qs qc,wb Q qs qc,sub_zero]
  rw [sum_eq_single T.val] at eq
  · rw [hi,lo,sub_zero] at eq
    exact one_ne_zero eq
  · intro U hu ne
    exact sub_eq_zero.mpr (same ⟨U,(mem_powersetCard.mp hu).2⟩ (fun e => ne (congrArg Subtype.val e)))
  · intro absent
    exact (absent (mem_powersetCard.mpr ⟨subset_insert ..,T.property⟩)).elim

end OMA.R_Erdos107_erdos_107_R1_H1_R3_H2_R1
