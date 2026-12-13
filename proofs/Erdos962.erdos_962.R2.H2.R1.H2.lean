import OMAReductions.R_Erdos962_erdos_962_R2_H2_R1

/-! A Rankin bound via comparison of two finite Euler products. -/
open Real Finset Filter
open scoped Classical

private lemma smoothEuler (N : ℕ) (s : ℝ) (hs : s < 0) :
    HasSum (fun m : Nat.smoothNumbers N => (m.val : ℝ)^s)
      (∏ p ∈ N.primesBelow, (1 - (p : ℝ)^s)⁻¹) := by
  have small (p : ℕ) (hp : p.Prime) : (p : ℝ)^s < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hs
  have eq (p n : ℕ) : ((↑(p^n) : ℝ))^s = ((p : ℝ)^s)^n := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun n => (n : ℝ)^s) (by simp)
    (by intros; rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)])
    (by
      intro p hp
      simp_rw [eq, Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (p : ℝ)^s from
        by positivity)]
      exact summable_geometric_of_lt_one (by positivity) (small p hp)) N
  convert h.2 using 1 <;> try rfl
  apply prod_congr rfl
  intro p hp
  simp_rw [eq]
  exact (tsum_geometric_of_lt_one (by positivity) (small p (Nat.mem_primesBelow.mp hp).2)).symm

private lemma seriesBound (d : ℝ) (hd : 0 < d) :
    (∑' n : ℕ, (n : ℝ)^(-1-d)) ≤ 1 + 1/d := by
  have hs : -1-d < -1 := by linarith
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x => x^(-1-d)) 1
    (by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by simp at hx; linarith) hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (by intro t ht; simp at ht; positivity)
  rw [integral_Ioi_rpow_of_lt hs (by norm_num)] at h
  rw [← (Real.summable_nat_rpow.mpr hs).sum_add_tsum_nat_add 2]
  norm_num [sum_range_succ, Real.zero_rpow (show -1-d ≠ 0 by linarith),
    show -1-d+1 = -d by ring] at h ⊢
  norm_num [add_assoc] at h; exact h

private lemma localBound (p d : ℝ) (hp : 2 ≤ p) (hd : 0 < d)
    (hl : log p * d ≤ 1/5) :
    (1-p^(-1+d))⁻¹ ≤ ((1-p^(-1-d))⁻¹)^6 := by
  have pp : 0 < p := by linarith
  have h0 := mul_nonneg (Real.log_nonneg (show 1 ≤ p by linarith)) hd.le
  have h1 : p^d ≤ 5/4 := by
    rw [Real.rpow_def_of_pos pp]
    exact (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-log p*d)).mpr (by linarith))
  have h2 : 4/5 ≤ p^(-d) := by
    rw [Real.rpow_def_of_pos pp, mul_neg]
    linarith [Real.add_one_le_exp (-(log p*d))]
  let x := p^(-1+d)
  let y := p^(-1-d)
  have hx : x ≤ 5/8 := by
    unfold x
    rw [Real.rpow_add pp, Real.rpow_neg_one, inv_mul_eq_div]
    exact (div_le_iff₀ pp).mpr (by linarith)
  have hy : y < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have yy : 0 ≤ y := by unfold y; positivity
  have xy : x ≤ 2*y := by
    unfold x y
    rw [sub_eq_add_neg, Real.rpow_add pp, Real.rpow_add pp, mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ 1 + (↑(6:ℕ) : ℝ)*y := by
      change (1-x)⁻¹ ≤ _
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
      norm_num
      nlinarith
    _ ≤ (1+y)^6 := one_add_mul_le_pow (by linarith) 6
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      change 1+y ≤ (1-y)⁻¹
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-y)]
      nlinarith

private lemma rankin (H : ℕ) (S : Finset ℕ) (sm : ∀ u ∈ S, u ∈ Nat.smoothNumbers (H+1))
    (d : ℝ) (hd : 0 < d) (hd' : d < 1) (hl : log H * d ≤ 1/5) :
    (∑ u ∈ S, (u : ℝ)^(-1+d)) ≤ (1+1/d)^6 := by
  let N := H+1
  let e : S → Nat.smoothNumbers N := fun u => ⟨u.val,sm u u.property⟩
  have h := smoothEuler N (-1+d) (by linarith)
  have k := smoothEuler N (-1-d) (by linarith)
  calc
    _ = ∑' u : S, (u.val : ℝ)^(-1+d) := by
      rw [tsum_fintype]
      exact (sum_attach S (fun n => (n : ℝ)^(-1+d))).symm
    _ ≤ ∑' u : Nat.smoothNumbers N, (u.val : ℝ)^(-1+d) :=
      Summable.tsum_le_tsum_of_inj e (fun a b hab => Subtype.ext (congrArg (fun z : Nat.smoothNumbers N => z.val) hab))
        (by intros; positivity) (fun _ => le_rfl) (hasSum_fintype _).summable h.summable
    _ = _ := h.tsum_eq
    _ ≤ (∏ p ∈ N.primesBelow, (1-(p : ℝ)^(-1-d))⁻¹)^6 := by
      rw [← prod_pow]
      apply Finset.prod_le_prod
      · intro p hp
        have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
        exact inv_nonneg.mpr (sub_nonneg.mpr
          (Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith : -1+d < 0)).le)
      intro p hp
      obtain ⟨l,r⟩ := Nat.mem_primesBelow.mp hp
      exact localBound p d (by exact_mod_cast r.two_le) hd
        ((mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast r.pos)
          (by exact_mod_cast Nat.le_of_lt_succ l : (p : ℝ) ≤ H)) hd.le).trans hl)
    _ ≤ _ := by
      rw [← k.tsum_eq]
      apply pow_le_pow_left₀ (by positivity)
      exact (Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ)^(-1-d)) (Nat.smoothNumbers N)
        (by intro n; positivity) (Real.summable_nat_rpow.mpr (by linarith))).trans (seriesBound d hd)

private lemma finishBound (x d : ℝ) (hx : 6 ≤ x) (hd : 0 < d) (hd' : d < 1)
    (db : 1+1/d ≤ x^2) (H : ℕ) (hp : 0 < H) (hl : log H * d ≤ 1/5)
    (S : Finset ℕ) (sm : ∀ u ∈ S, u ∈ Nat.smoothNumbers (H+1))
    (big : ∀ u ∈ S, 14 * log x ≤ log u * d) :
    (x / √H)^2 * (∑ u ∈ S, (H:ℝ)/(u:ℝ)) ≤ 1 := by
  have xp : 0 < x := by linarith
  have b : x^14 * (∑ u ∈ S, 1/(u:ℝ)) ≤ (x^2)^6 := calc
    _ ≤ ∑ u ∈ S, (u:ℝ)^(-1+d) := by
      rw [mul_sum]
      apply sum_le_sum
      intro u hu
      have up : (0:ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero (sm u hu).1
      rw [Real.rpow_add up, Real.rpow_neg_one, one_div, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_def_of_pos up, ← Real.exp_log (show 0 < x^14 by positivity), Real.log_pow]
      exact Real.exp_le_exp.mpr (by norm_num; exact big u hu)
    _ ≤ _ := rankin H S sm d hd hd' hl
    _ ≤ (x^2)^6 := pow_le_pow_left₀ (by positivity) db _
  have hh : (0:ℝ) < H := by exact_mod_cast hp
  rw [div_pow, Real.sq_sqrt hh.le]
  simp_rw [div_eq_mul_inv, ← mul_sum]
  simp_rw [one_div] at b
  rw [← mul_assoc, mul_assoc (x^2), inv_mul_cancel₀ hh.ne', mul_one]
  apply le_of_mul_le_mul_left _ (show 0 < (x^2)^6 by positivity)
  rw [mul_one, ← mul_assoc, show (x^2)^6*x^2 = x^14 by ring]
  exact b

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R2_H2_R1.H2 := by
  intro ε _ he
  have tend : Tendsto (fun j : ℕ => (j:ℝ)+6) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) (fun _ => by simp) tendsto_natCast_atTop_atTop
  have ev := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
    (by norm_num : (0:ℝ) < 1/1000)
  apply eventually_atTop.1
  filter_upwards [tend.eventually ev, tend.eventually (eventually_ge_atTop 10000)] with j hj hx
  let x := (j:ℝ)+6
  let y := x^(3/4:ℝ)
  let z := x^(1/4:ℝ)
  change 10000 ≤ x at hx
  have xp : 0 < x := by linarith
  have yp : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have yz : y*z = x := by
    unfold y z
    rw [← Real.rpow_add xp, show (3/4:ℝ)+1/4 = 1 by norm_num, Real.rpow_one]
  have zl : 10 ≤ z := by
    have h : z^4 = x := by
      unfold z
      rw [← Real.rpow_mul_natCast xp.le]; norm_num
    by_contra! h'
    have zn : 0 ≤ z := by unfold z; positivity
    linarith [pow_lt_pow_left₀ h' zn (by decide : 4 ≠ 0)]
  change ‖log x‖ ≤ 1/1000 * ‖z‖ at hj
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ z)] at hj
  have lg := (le_abs_self (log x)).trans hj
  let k := ⌊((j:ℝ)+1)^(1/2+ε)⌋₊
  let H : ℕ := 2^k
  have hp : 0 < H := by unfold H; positivity
  have ky : (k:ℝ) ≤ y := calc
    _ ≤ ((j:ℝ)+1)^(1/2+ε) := Nat.floor_le (by positivity)
    _ ≤ ((j:ℝ)+1)^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    _ ≤ y := Real.rpow_le_rpow (by positivity) (by unfold x; linarith) (by norm_num)
  have lh : log H ≤ y := by
    unfold H
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]
  have yx : 10*y ≤ x := by nlinarith
  let d := 1/(5*y)
  have dp : 0 < d := by unfold d; exact div_pos one_pos (by linarith)
  have ds : d < 1 := by unfold d; rw [div_lt_iff₀ (by linarith : 0 < 5*y)]; linarith
  have db : 1+1/d ≤ x^2 := by unfold d; rw [one_div_div]; nlinarith
  have hl : log H * d ≤ 1/5 := by
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 5*y)]
    linarith
  dsimp only
  intro a lo _hi
  change 2^j ≤ a*H at lo
  apply finishBound x d (by linarith) dp ds db H hp hl
  · intro u hu
    exact Nat.mem_smoothNumbers'.mpr fun p pr dv =>
      Nat.lt_succ_of_le ((mem_filter.mp hu).2 p pr dv)
  intro u hu
  have au : a+1 ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have up : 0 < u := by omega
  have m : 2^j ≤ u*H := lo.trans (Nat.mul_le_mul_right H (by omega))
  have lm := Real.log_le_log (by positivity : (0:ℝ) < 2^j)
    (by exact_mod_cast m : (2:ℝ)^j ≤ (u:ℝ)*H)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at lm
  have ju : x/3 ≤ log u := by
    have jx : (j:ℝ)+6 = x := rfl
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) j]
  unfold d
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 5*y)]
  nlinarith [mul_le_mul_of_nonneg_left lg (by linarith : 0 ≤ y)]
