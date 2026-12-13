import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1

namespace OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R2
open Finset

/-- The deletion matching lemma for a minimal Hall obstruction. -/
def H1 : Prop := ∀ (F : ℕ → Finset ℕ) (J : Finset ℕ),
    (J.biUnion F).card < J.card →
    (∀ S ⊂ J, S.card ≤ (S.biUnion F).card) →
    ∀ x ∈ J, ∃ f : ℕ → ℕ, Set.InjOn f ↑(J.erase x) ∧
      (∀ i ∈ J.erase x, f i ∈ F i) ∧ (J.erase x).image f = J.biUnion F

/-- A prime-labelled configuration cannot absorb an extra entry with at least
three prime factors, each of whose full primary powers recurs in the configuration. -/
def H2 : Prop := ∀ (n k : ℕ), k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) →
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), S ⊆ range k → Set.InjOn f ↑S →
    (∀ i ∈ S, f i ∈ (n+i+1).primeFactors ∧ (n+i+1).primeFactors ⊆ S.image f) →
    ∀ x < k, x ∉ S → 3 ≤ (n+x+1).primeFactors.card →
    (n+x+1).primeFactors ⊆ S.image f →
    (∀ p ∈ (n+x+1).primeFactors, ∃ i ∈ S,
      p^(n+x+1).factorization p ∣ n+i+1) → False

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H2_R1.H2 := by
  classical
  intro matchDel exclude n _ k hk hl hc a D hb P _ _ _
  let F (i : ℕ) := (n+i+1).primeFactors
  let T := (Icc a (a+D)).filter fun i => F i ⊆ P
  change T.card ≤ P.card
  by_contra! ht
  have sub : T.biUnion F ⊆ P := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).2 hp
  let C := T.powerset.filter fun J => (J.biUnion F).card < J.card
  have hT : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    (card_le_card sub).trans_lt ht⟩
  obtain ⟨J,hJ,hmin⟩ := exists_min_image C card ⟨T,hT⟩
  obtain ⟨hs,bad⟩ := mem_filter.mp hJ
  have hjt := mem_powerset.mp hs
  have small (S : Finset ℕ) (hS : S ⊂ J) : S.card ≤ (S.biUnion F).card := by
    by_contra! h
    exact (card_lt_card hS).not_ge (hmin S
      (mem_filter.mpr ⟨mem_powerset.mpr (hS.1.trans hjt),h⟩))
  have bound (i : ℕ) (hi : i ∈ J) : i < k :=
    lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp (hjt hi)).1).2 hb
  have ne : J.Nonempty := card_pos.mp (by omega)
  have peaks (p : ℕ) : ∃ j ∈ J, ∀ i ∈ J,
      (n+i+1).factorization p ≤ (n+j+1).factorization p :=
    exists_max_image J _ ne
  choose g hg hmax using peaks
  have lt : ((J.biUnion F).image g).card < J.card := card_image_le.trans_lt bad
  obtain ⟨x,hx,hfree⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨f,hf,hmem,he⟩ := matchDel F J bad small x hx
  have cov (i : ℕ) (hi : i ∈ J) : F i ⊆ (J.erase x).image f := by
    rw [he]
    exact fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩
  let m := n+x+1
  have repeatPow (p : ℕ) (hp : p ∈ m.primeFactors) :
      ∃ i ∈ J.erase x, p^m.factorization p ∣ n+i+1 := by
    have hn : g p ≠ x := fun e => hfree (mem_image.mpr
      ⟨p,mem_biUnion.mpr ⟨x,hx,hp⟩,e⟩)
    exact ⟨g p,mem_erase.mpr ⟨hn,hg p⟩,
      (Nat.pow_dvd_pow p (hmax p x hx)).trans (Nat.ordProj_dvd _ p)⟩
  have bx := bound x hx
  refine exclude n k hk hl hc (J.erase x) f
    (fun i hi => mem_range.mpr (bound i (mem_erase.mp hi).2)) hf
    (fun i hi => ⟨hmem i hi,cov i (mem_erase.mp hi).2⟩)
    x bx (notMem_erase _ _) ?_ (cov x hx) repeatPow
  by_contra! few
  have upper : m ≤ k^m.primeFactors.card := by
    calc
      m = ∏ p ∈ m.primeFactors, p^m.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by dsimp [m]; omega)
      _ ≤ _ := by
        apply prod_le_pow_card
        intro p hp
        obtain ⟨i,hi,hd⟩ := repeatPow p hp
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have bi := bound i hi
        have hd' : p^m.factorization p ∣ n+x+1 := Nat.ordProj_dvd m p
        rcases lt_or_gt_of_ne hne with h|h
        · exact (Nat.le_of_dvd (by omega : 0 < (n+x+1)-(n+i+1))
            (Nat.dvd_sub hd' hd)).trans (by omega)
        · exact (Nat.le_of_dvd (by omega : 0 < (n+i+1)-(n+x+1))
            (Nat.dvd_sub hd hd')).trans (by omega)
  have le := upper.trans (Nat.pow_le_pow_right (by omega : 0 < k)
    (show m.primeFactors.card ≤ 2 from Nat.le_of_lt_succ few))
  rw [pow_two] at le
  dsimp [m] at le
  omega

end OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R2
