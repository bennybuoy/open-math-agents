import OMAReductions.R_Erdos733_erdos_733_variants_limit_exists_R2_H1_R1

/-! A finite geometric generating function bound for sparse profiles. -/
open Finset Filter

private lemma geomBound (a : ℝ) (ha : 0 < a) (t : Finset ℕ) :
    (∑ i ∈ t, (a / (1+a))^i) ≤ 1+a := by
  let q := a / (1+a)
  have hq : 0 < q := by unfold q; positivity
  have h : q < 1 := (div_lt_one (by positivity : 0 < 1+a)).2 (by linarith)
  have he : (1+a)*q = a := by unfold q; field_simp
  calc
    _ ≤ ∑ i ∈ range (t.sup id + 1), q^i := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
      · intros; positivity
    _ ≤ 1+a := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
      have hg := geom_sum_mul q (t.sup id + 1)
      nlinarith [show 0 ≤ q^(t.sup id + 1) by positivity]

private lemma weightBound (a : ℝ) (ha : 0 < a) (s : Finset ℕ)
    (T : Finset (ℕ → ℕ)) (hs : ∀ f ∈ T, ∀ x ∉ s, f x = 0) :
    (∑ f ∈ T, (a / (1+a))^(∑ x ∈ s, f x)) ≤ (1+a)^s.card := by
  classical
  let q := a / (1+a)
  have hq : 0 < q := by unfold q; positivity
  let t := fun x : ℕ => T.image (fun f => f x)
  let r : (ℕ → ℕ) → (x : ℕ) → x ∈ s → ℕ := fun f x _ => f x
  have hi : Set.InjOn r ↑T := by
    intro f hf g hg e
    funext x
    by_cases hx : x ∈ s
    · exact congrFun (congrFun e x) hx
    · rw [hs f hf x hx, hs g hg x hx]
  calc
    _ = ∑ p ∈ T.image r, ∏ x ∈ s.attach, q^(p x.val x.property) := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro f _
      exact ((prod_attach s (fun x => q^(f x))).trans (prod_pow_eq_pow_sum s f q)).symm
    _ ≤ ∑ p ∈ s.pi t, ∏ x ∈ s.attach, q^(p x.val x.property) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
        exact mem_pi.mpr fun x _ => mem_image.mpr ⟨f,hf,rfl⟩
      · intros; positivity
    _ = ∏ x ∈ s, ∑ i ∈ t x, q^i := (prod_sum s t (fun _ i => q^i)).symm
    _ ≤ ∏ _x ∈ s, (1+a) := prod_le_prod (by intros; positivity) (fun x _ => geomBound a ha (t x))
    _ = _ := prod_const _

theorem OMA.solution : OMA.R_Erdos733_erdos_733_variants_limit_exists_R2_H1_R1.H3 := by
  classical
  intro k C δ hd
  let a : ℝ := (δ/2) / (k+1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  let q := a / (1+a)
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := (div_lt_one (by positivity : 0 < 1+a)).2 (by linarith)
  have hl := neg_pos.mpr (Real.log_neg hq hq1)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ((-Real.log q)*C / (δ/2)) (by norm_num : (1:ℝ) < 2)
  replace hb := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hb
  refine ⟨b, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm S hS H
  let s := range (k*m+1)
  have hw := weightBound a ha s hS.toFinset (by
    intro f hf x hx
    exact (H f (hS.mem_toFinset.mp hf)).1 x (by simp [s] at hx; omega))
  have hlow : (S.ncard : ℝ) * Real.exp (-(δ/2*m)) ≤ (1+a)^s.card := by
    apply le_trans _ hw
    rw [Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro f hf
    let n := ∑ x ∈ s, f x
    have hn : (2:ℝ)^b * n ≤ (C:ℝ)*m := by
      exact_mod_cast (H f (hS.mem_toFinset.mp hf)).2
    change Real.exp _ ≤ q^n
    rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos hq n), Real.log_exp, Real.log_pow]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^b)
    linarith only [mul_le_mul_of_nonneg_left hn hl.le,
      mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α := ℝ) m)]
  by_cases hz : S.ncard = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  have hp : (0:ℝ) < S.ncard := by positivity
  have ht := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hlow
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at ht
  have hc : (s.card : ℝ) ≤ (k+1 : ℝ)*m := by
    simp only [s, card_range]
    exact_mod_cast (show k*m+1 ≤ (k+1)*m by rw [add_mul, one_mul]; omega)
  have hu : (s.card : ℝ)*Real.log (1+a) ≤ δ/2*m := by
    calc
      _ ≤ (s.card : ℝ)*a := by
        gcongr
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a)]
      _ ≤ ((k+1 : ℝ)*m)*a := mul_le_mul_of_nonneg_right hc ha.le
      _ = _ := by unfold a; field_simp
  linarith
