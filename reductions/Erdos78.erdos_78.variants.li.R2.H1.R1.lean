import OMAReductions.R_Erdos78_erdos_78_variants_li_R2

namespace OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1
open ComplexityTheory Filter Finset
open scoped Classical

/-- Only test disjoint rectangular sources of one prescribed cardinality. -/
def H1 : Prop := ∃ D : ℕ, ∃ f : List Bool × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ, (∀ a ∈ A, a < 2^w) →
      (∀ b ∈ B, b < 2^w) → Disjoint A B → A.card = w^D → B.card = w^D →
      ∀ c : Bool, A.card * B.card ≤ 3*((A ×ˢ B).filter (fun z =>
        f (List.replicate w true,z.1 ^^^ z.2) = c)).card

/-- Extend a lower bound on blocks to an additive count, losing at most one block. -/
def H2 : Prop := ∀ (S : Finset ℕ) (k b : ℕ) (F : Finset ℕ → ℕ), 0 < k →
    (∀ A B : Finset ℕ, Disjoint A B → F A + F B ≤ F (A ∪ B)) →
    (∀ A ⊆ S, A.card = k → k*b ≤ F A) →
    (S.card-k)*b ≤ F S

theorem packing : H2 := by
  intro S k b F hk add block
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : k ≤ S.card
    · obtain ⟨A, sub, size⟩ := exists_subset_card_eq h
      have d : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ ha h => (mem_sdiff.mp h).2 ha
      have u : A ∪ (S \ A) = S := union_sdiff_of_subset sub
      have small : (S \ A) ⊂ S := by
        apply ssubset_iff_of_subset sdiff_subset |>.mpr
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
        exact ⟨x,sub hx,fun hx' => (mem_sdiff.mp hx').2 hx⟩
      have recb := ih _ small (fun B hB => block B (hB.trans sdiff_subset))
      have step := add A (S \ A) d
      rw [u] at step
      rw [card_sdiff_of_subset sub,size] at recb
      calc
        _ ≤ (k + (S.card-k-k))*b := Nat.mul_le_mul_right _ (by omega)
        _ ≤ F S := by rw [add_mul]; exact (Nat.add_le_add (block A sub size) recb).trans step
    · simp [Nat.sub_eq_zero_of_le (by omega : S.card ≤ k)]

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R2.H1 := by
  rintro ⟨D,f,hf,flat⟩ pack
  refine ⟨D+1,f,hf,?_⟩
  filter_upwards [flat,eventually_ge_atTop 12] with w hw big
  intro S lim sz c
  let k := w^D
  have hk : 0 < k := by unfold k; positivity
  rw [pow_succ] at sz
  have large : k*12 ≤ S.card := (Nat.mul_le_mul_left k big).trans sz
  let P := fun z : ℕ × ℕ => f (List.replicate w true,z.1 ^^^ z.2) = c
  let N := fun A B : Finset ℕ => 3*((A ×ˢ B).filter P).card
  have bound : (S.card-k)*(S.card-k-k) ≤ N S S := by
    apply pack S k _ (fun A => N A S) hk
    · intro A B d
      dsimp [N]
      rw [union_product,filter_union,card_union_of_disjoint,mul_add]
      · exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
          (disjoint_product.mpr (Or.inl d))
    intro A sub size
    have inner : ((S \ A).card-k)*k ≤ N A (S \ A) := by
      apply pack (S \ A) k k (N A) hk
      · intro B C d
        dsimp [N]
        rw [product_union,filter_union,card_union_of_disjoint,mul_add]
        · exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
            (disjoint_product.mpr (Or.inr d))
      intro B hb sb
      have d : Disjoint A B := Finset.disjoint_left.mpr fun _ ha h => (mem_sdiff.mp (hb h)).2 ha
      have test := hw A B (fun a ha => lim a (sub ha))
        (fun b h => lim b (sdiff_subset (hb h))) d size sb c
      rw [size,sb] at test
      exact test
    rw [card_sdiff_of_subset sub,size,mul_comm] at inner
    exact inner.trans (Nat.mul_le_mul_left 3 (card_le_card
      (filter_subset_filter P (product_subset_product (Subset.refl A) sdiff_subset))))
  have h : 3*S.card^2 ≤ 4*((S.card-k)*(S.card-k-k)) := by
    have a : 11*S.card ≤ 12*(S.card-k) := by omega
    have b : 10*S.card ≤ 12*(S.card-k-k) := by omega
    nlinarith only [Nat.mul_le_mul a b, Nat.zero_le (S.card^2)]
  change S.card^2 ≤ 4*((S ×ˢ S).filter P).card
  unfold N at bound
  omega

end OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1
