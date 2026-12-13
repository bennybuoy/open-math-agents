import OMAReductions.R_Erdos101_erdos_101_R17_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma splitCount (E : Finset (ℝ² × ℝ²)) (X Y U V : Finset ℝ²)
    (hu : U ⊆ X) (hv : V ⊆ Y) :
    ((E ∩ (X ×ˢ Y)).card : ℝ) =
      (E ∩ ((X \ U) ×ˢ Y)).card + (E ∩ (U ×ˢ (Y \ V))).card +
      (E ∩ (U ×ˢ V)).card := by
  have split (a b c : Finset (ℝ² × ℝ²)) (h : b ⊆ a) (hc : c = a \ b) :
      ((E ∩ a).card : ℝ) = (E ∩ c).card + (E ∩ b).card := by
    have eq : E ∩ c = (E ∩ a) \ (E ∩ b) := by
      subst c
      ext p
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [eq]
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card
      (show E ∩ b ⊆ E ∩ a from Finset.inter_subset_inter (Finset.Subset.refl _) h)).symm
  rw [split (X ×ˢ Y) (U ×ˢ Y) ((X \ U) ×ˢ Y) (by
        intro p hp
        exact Finset.mem_product.mpr ⟨hu (Finset.mem_product.mp hp).1, (Finset.mem_product.mp hp).2⟩)
      (by ext p; simp only [Finset.mem_product, Finset.mem_sdiff]; tauto),
    split (U ×ˢ Y) (U ×ˢ V) (U ×ˢ (Y \ V)) (by
        intro p hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1, hv (Finset.mem_product.mp hp).2⟩)
      (by ext p; simp only [Finset.mem_product, Finset.mem_sdiff]; tauto), add_assoc]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R2_H2_R1.H1 := by
  intro d ε hd hd1 he he1
  let q := d * ε / 8
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by unfold q; nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / q)
  refine ⟨q ^ N * d, by positivity, ?_⟩
  intro A B E n ha hb hE dense
  let area (X Y : Finset ℝ²) : ℝ := (X ×ˢ Y).card
  let edges (X Y : Finset ℝ²) : ℝ := (E ∩ (X ×ˢ Y)).card
  have cap (X Y : Finset ℝ²) : edges X Y ≤ area X Y :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  by_contra! bad
  have iter (k : ℕ) (hk : k ≤ N) :
      ∃ X ⊆ A, ∃ Y ⊆ B, q ^ k * d * (n : ℝ)^2 ≤ area X Y ∧
        (d + k * q) * area X Y ≤ edges X Y := by
    induction k with
    | zero =>
      have eq : edges A B = E.card := by simp [edges, Finset.inter_eq_left.mpr hE]
      rw [← eq] at dense
      have le : area A B ≤ (n : ℝ)^2 := by
        unfold area
        rw [Finset.card_product, sq]
        exact_mod_cast Nat.mul_le_mul ha hb
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨A, Finset.Subset.refl _, B, Finset.Subset.refl _, dense.trans (cap A B),
        (mul_le_mul_of_nonneg_left le hd.le).trans dense⟩
    | succ k ih =>
      obtain ⟨X, hx, Y, hy, size, rich⟩ := ih (by omega)
      have big : q ^ N * d * (n : ℝ)^2 ≤ area X Y :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hq.le hq1 (show k ≤ N by omega)) hd.le) (sq_nonneg _)) size
      obtain ⟨U, hu, V, hv, large, few⟩ := bad X hx Y hy big
      change ε * area X Y ≤ area U V at large
      change edges U V < d / 2 * area U V at few
      let r := d + (k : ℝ) * q
      change r * area X Y ≤ edges X Y at rich
      let P := X \ U
      let Q := Y \ V
      have total : area X Y = area P Y + area U Q + area U V := by
        have a : ((X \ U).card : ℝ) + U.card = X.card := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hu
        have b : ((Y \ V).card : ℝ) + V.card = Y.card := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hv
        simp only [area, P, Q, Finset.card_product, Nat.cast_mul]
        rw [← a, ← b]
        ring
      have sum : edges X Y = edges P Y + edges U Q + edges U V :=
        splitCount E X Y U V hu hv
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, pow_succ]
      by_contra! fail
      have bound (S T : Finset ℝ²) (hs : S ⊆ A) (ht : T ⊆ B) :
          edges S T ≤ (r + q) * area S T + q * area X Y := by
        have pos : 0 ≤ area S T := by unfold area; positivity
        have pos' : 0 ≤ area X Y := by unfold area; positivity
        by_cases h : q * area X Y ≤ area S T
        · have low := fail S hs T ht (by
            calc
              _ = q * (q ^ k * d * (n : ℝ)^2) := by ring
              _ ≤ _ := (mul_le_mul_of_nonneg_left size hq.le).trans h)
          exact low.le.trans (le_add_of_nonneg_right (by positivity))
        · exact (cap S T).trans ((le_of_not_ge h).trans
            (le_add_of_nonneg_left (by unfold r; positivity)))
      have left := bound P Y (Finset.sdiff_subset.trans hx) hy
      have right := bound U Q (hu.trans hx) (Finset.sdiff_subset.trans hy)
      have loss : 4 * q * area X Y ≤ d / 2 * area U V := by
        unfold q
        linarith [mul_le_mul_of_nonneg_left large hd.le]
      have extra : 0 ≤ (r + q - d) * area U V := by
        have : 0 ≤ r + q - d := by unfold r; linarith [show 0 ≤ (k : ℝ) * q by positivity]
        exact mul_nonneg this (by unfold area; positivity)
      have slack : 0 ≤ q * area X Y := by unfold area; positivity
      linarith only [left, right, sum, rich, few, loss, extra, slack,
        congrArg (fun z => (r + q) * z) total]
  obtain ⟨X, hx, Y, hy, size, rich⟩ := iter N le_rfl
  obtain ⟨U, hu, V, hv, _, few⟩ := bad X hx Y hy size
  have pos : 0 < area X Y := by
    apply lt_of_le_of_ne (by unfold area; positivity)
    intro hz
    have zero : (X ×ˢ Y).card = 0 := by unfold area at hz; exact_mod_cast hz.symm
    have sub : U ×ˢ V ⊆ X ×ˢ Y := by
      intro p hp
      exact Finset.mem_product.mpr ⟨hu (Finset.mem_product.mp hp).1, hv (Finset.mem_product.mp hp).2⟩
    have z := Finset.card_le_card sub
    rw [zero] at z
    rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero, mul_zero] at few
    exact (not_lt_of_ge (Nat.cast_nonneg _)) few
  have high : 1 < d + N * q := by linarith [(div_lt_iff₀ hq).mp hN]
  exact (not_lt_of_ge (rich.trans (cap X Y))) (by simpa using mul_lt_mul_of_pos_right high pos)
