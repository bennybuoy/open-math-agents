import OMAReductions.R_Erdos78_erdos_78_variants_li_R1

/-! A moment criterion for a majority disperser. On each flat product source
we allow a different set of unreliable votes. The remaining signed sum,
in units of its typical fluctuation, only needs three moment estimates.
The proof also works for a different bounded perturbation at every input. -/

open Filter ComplexityTheory

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1

/-- Construct a sampler on exact-size sources. A possible route is to
generate almost four-wise independent votes outside a small bad set,
taking x to be the normalized sum over the good coordinates. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ F : (List Bool × ℕ × ℕ) → List Bool, IsPolyTime F ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2^w) → (∀ b ∈ B, b < 2^w) →
      A.card = w^D → B.card = w^D →
      ∃ r : ℝ, 0 < r ∧ ∃ x : ℕ × ℕ → ℝ, (|∑ p ∈ (A ×ˢ B), x p| ≤ ((A ×ˢ B).card : ℝ) / 100 ∧
      9 * ((A ×ˢ B).card : ℝ) / 10 ≤ ∑ p ∈ (A ×ˢ B), x p ^ 2 ∧
      (∑ p ∈ (A ×ˢ B), x p ^ 4) ≤ 4 * ((A ×ˢ B).card : ℝ)) ∧
        ∀ p ∈ A ×ˢ B, |(Int.cast ((F (List.replicate w true, p)).map (fun b => if b then (1 : ℤ) else -1)).sum : ℝ) / r - x p| ≤ 1/20

/-- Postprocess a polynomial-time list output by strict majority. -/
def H2 : Prop :=
  ∀ F : (List Bool × ℕ × ℕ) → List Bool, IsPolyTime F →
    IsPolyTime (fun z : (List Bool × ℕ × ℕ) => decide (0 < ((F z).map (fun b => if b then (1 : ℤ) else -1)).sum))

lemma upper_tail {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ → ℝ}
    (hs : 0 < S.card) (h : |∑ p ∈ S, x p| ≤ (S.card : ℝ) / 100 ∧
      9 * (S.card : ℝ) / 10 ≤ ∑ p ∈ S, x p ^ 2 ∧
      (∑ p ∈ S, x p ^ 4) ≤ 4 * (S.card : ℝ)) : ∃ p ∈ S, 1/20 < x p := by
  by_contra! hn
  have bound := Finset.sum_le_sum (s := S) (f := fun p => (x p)^2)
    (g := fun p => (x p)^4 / 8 + (1:ℝ)/5 - 2 * x p) (by
      intro p hp
      have ht := hn p hp
      by_cases hl : -2 ≤ x p
      · nlinarith [mul_nonneg (show 0 ≤ x p + 2 by linarith)
          (show 0 ≤ 1/20 - x p by linarith), sq_nonneg (x p ^ 2)]
      · have t := mul_nonneg (sq_nonneg (x p + 2)) (show 0 ≤ 4 - x p by linarith)
        nlinarith [mul_nonneg t (show 0 ≤ -x p by linarith)])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at bound
  obtain ⟨h₁,h₂,h₄⟩ := h
  have hc : (0:ℝ) < S.card := by exact_mod_cast hs
  linarith [(abs_le.mp h₁).1]

lemma lower_tail {S : Finset (ℕ × ℕ)} {x : ℕ × ℕ → ℝ}
    (hs : 0 < S.card) (h : |∑ p ∈ S, x p| ≤ (S.card : ℝ) / 100 ∧
      9 * (S.card : ℝ) / 10 ≤ ∑ p ∈ S, x p ^ 2 ∧
      (∑ p ∈ S, x p ^ 4) ≤ 4 * (S.card : ℝ)) : ∃ p ∈ S, x p < -(1/20) := by
  have hm : |∑ p ∈ S, (-x p)| ≤ (S.card : ℝ) / 100 ∧
      9 * (S.card : ℝ) / 10 ≤ ∑ p ∈ S, (-x p) ^ 2 ∧
      (∑ p ∈ S, (-x p) ^ 4) ≤ 4 * (S.card : ℝ) := by
    simpa [Finset.sum_neg_distrib, show ∀ a : ℝ, (-a)^4 = a^4 by intro a; ring] using h
  obtain ⟨p,hp,ht⟩ := upper_tail hs hm
  exact ⟨p,hp,by linarith⟩

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1.H1 := by
  rintro ⟨D,F,hF,h⟩ hmaj
  refine ⟨D,_,hmaj F hF,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with w hw hw1
  intro A B ha hb hA hB c
  obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨V,hV,hv⟩ := Finset.exists_subset_card_eq hB
  obtain ⟨r,hr,x,hm,he⟩ := hw U V (fun a h' => ha a (hU h'))
    (fun b h' => hb b (hV h')) hu hv
  have hs : 0 < (U ×ˢ V).card := by
    rw [Finset.card_product,hu,hv]
    exact Nat.mul_pos (pow_pos hw1 _) (pow_pos hw1 _)
  have hit : ∃ p ∈ U ×ˢ V, decide (0 < ((F (List.replicate w true,p)).map (fun b => if b then (1 : ℤ) else -1)).sum) = c := by
    cases c
    · obtain ⟨p,hp,ht⟩ := lower_tail hs hm
      refine ⟨p,hp,decide_eq_false ?_⟩
      have t := (abs_le.mp (he p hp)).2
      intro ht'
      have pos : (0:ℝ) < Int.cast ((F (List.replicate w true,p)).map (fun b => if b then (1 : ℤ) else -1)).sum := Int.cast_pos.mpr ht'
      linarith only [t, ht, div_pos pos hr]
    · obtain ⟨p,hp,ht⟩ := upper_tail hs hm
      refine ⟨p,hp,decide_eq_true ?_⟩
      have t := (abs_le.mp (he p hp)).1
      have pos : (0:ℝ) < (Int.cast ((F (List.replicate w true,p)).map (fun b => if b then (1 : ℤ) else -1)).sum : ℝ) / r := by linarith
      have := (lt_div_iff₀ hr).mp pos
      rw [zero_mul] at this
      exact Int.cast_pos.mp this
  obtain ⟨⟨u,v⟩,hp,ht⟩ := hit
  exact ⟨u,hU (Finset.mem_product.mp hp).1,v,hV (Finset.mem_product.mp hp).2,ht⟩

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1
