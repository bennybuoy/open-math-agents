import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2

/-!
Peel blocks with fewer than n neighbours and fold blocks whose open
neighbourhood is contained in that of a disjoint block. Both moves preserve
colourability in reverse. The remaining open neighbourhoods form an antichain.
The pair-only base case can use the sum of the two endpoints modulo n.
-/

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R2

open Finset Filter
open scoped Classical

/-- Colour the pairs by a single rule on the ambient vertex set. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ c : Finset (Fin n) → Fin n,
    ∀ A B : Finset (Fin n), A.card = 2 → B.card = 2 → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B

/-- Linear cores with a large block, minimum overlap degree at least n,
and a private neighbour for each ordered pair of disjoint blocks. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Finset (Fin n)),
    (∀ A ∈ T, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ A ∈ T, ∀ B ∈ T, ∀ i j : Fin n, i ≠ j → i ∈ A → j ∈ A →
      i ∈ B → j ∈ B → A = B) →
    (∃ A ∈ T, 3 ≤ A.card) →
    (∀ A ∈ T, n ≤ ((T.erase A).filter fun B => (A ∩ B).Nonempty).card) →
    (∀ A ∈ T, ∀ B ∈ T, A ≠ B → ¬ (A ∩ B).Nonempty →
      ∃ C ∈ T.erase A, (A ∩ C).Nonempty ∧ ¬ (B ∩ C).Nonempty) →
    ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ T, ∀ B ∈ T, A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2.H1 := by
  classical
  intro pairs core
  unfold H1 at pairs
  unfold H2 at core
  unfold OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2.H1
  filter_upwards [pairs, core] with n hp hc
  intro K size unique _ _
  suffices aux : ∀ T ⊆ K, ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B by
    obtain ⟨c,h⟩ := aux K Subset.rfl
    exact ⟨fun A => c A.val, fun A B ne => h _ A.property _ B.property
      (fun e => ne (Subtype.ext e))⟩
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro sub
    by_cases big : ∃ A ∈ T, 3 ≤ A.card
    swap
    · obtain ⟨c,h⟩ := hp
      have two (A) (ha : A ∈ T) : A.card = 2 :=
        le_antisymm (by by_contra! e; exact big ⟨A,ha,e⟩) (size A (sub ha)).1
      exact ⟨c, fun A ha B hb => h A B (two A ha) (two B hb)⟩
    have liftColor (A) (ha : A ∈ T)
        (free : ∀ c : Finset (Fin n) → Fin n,
          (∀ X ∈ T.erase A, ∀ Y ∈ T.erase A, X ≠ Y →
            (X ∩ Y).Nonempty → c X ≠ c Y) →
          ∃ k, ∀ B ∈ T.erase A, (A ∩ B).Nonempty → k ≠ c B) :
        ∃ c : Finset (Fin n) → Fin n, ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y →
          (X ∩ Y).Nonempty → c X ≠ c Y := by
      obtain ⟨c,h⟩ := ih _ (erase_ssubset ha) (Subset.trans (erase_subset _ _) sub)
      obtain ⟨k,hk⟩ := free c h
      refine ⟨fun X => if X = A then k else c X, ?_⟩
      intro X hx Y hy ne meet
      by_cases ex : X = A
      · subst X
        simpa [ne.symm] using hk Y (mem_erase.mpr ⟨ne.symm,hy⟩) meet
      by_cases ey : Y = A
      · subst Y
        simpa [ex] using (hk X (mem_erase.mpr ⟨ex,hx⟩)
          (by rwa [inter_comm])).symm
      simpa [ex,ey] using h X (mem_erase.mpr ⟨ex,hx⟩) Y (mem_erase.mpr ⟨ey,hy⟩) ne meet
    by_cases deg : ∀ A ∈ T, n ≤ ((T.erase A).filter fun B => (A ∩ B).Nonempty).card
    swap
    · push Not at deg
      obtain ⟨A,ha,small⟩ := deg
      apply liftColor A ha
      intro c _
      let N := (T.erase A).filter fun B => (A ∩ B).Nonempty
      have miss : ¬ univ ⊆ N.image c := by
        intro incl
        have bound := (card_le_card incl).trans card_image_le
        exact small.not_ge (by simpa [N] using bound)
      obtain ⟨k,_,hk⟩ := not_subset.mp miss
      exact ⟨k, fun B hb meet e => hk (mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,meet⟩,e.symm⟩)⟩
    by_cases sep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ¬ (A ∩ B).Nonempty →
        ∃ C ∈ T.erase A, (A ∩ C).Nonempty ∧ ¬ (B ∩ C).Nonempty
    · exact hc T (fun A ha => size A (sub ha))
        (fun A ha B hb i j ne ai aj bi bj =>
          (unique i j ne).unique ⟨sub ha,ai,aj⟩ ⟨sub hb,bi,bj⟩) big deg sep
    push Not at sep
    obtain ⟨A,ha,B,hb,ne,dis,dom⟩ := sep
    apply liftColor A ha
    intro c h
    refine ⟨c B, fun C hC meet => h B (mem_erase.mpr ⟨ne.symm,hb⟩) C hC ?_ (dom C hC meet)⟩
    intro e
    subst C
    exact (nonempty_iff_ne_empty.mp meet) dis

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R2
