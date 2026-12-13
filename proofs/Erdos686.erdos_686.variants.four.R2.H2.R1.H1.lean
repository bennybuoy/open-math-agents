import OMAReductions.R_Erdos686_erdos_686_variants_four_R2_H2_R1

/-! Pair opposite factors of the rising factorial to bound growth at the midpoint. -/

open Finset

private theorem growth (k : ℕ) (d m r : ℝ) (hk : 5 ≤ k) (hd : (k : ℝ) ≤ d)
    (hm : 0 < m) (hr : 1 < r) (hp : r ^ k = 4)
    (hu : m ≤ d / (r - 1) + 1) : 3 < (1 + d / m) ^ k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 0 < d := by linarith
  have hr' : r < 7/5 := by
    by_contra! h
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/5) h 5
    have h₂ := pow_le_pow_right₀ hr.le hk
    norm_num at h₁
    linarith
  have hx : 0 < r - 1 := by linarith
  have h : r - (r-1)^2 / d ≤ 1 + d / m := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hm]
    calc
      _ ≤ (r - (r-1)^2 / d - 1) * (d / (r-1) + 1) := by
        apply mul_le_mul_of_nonneg_left hu
        have : (r-1)^2 / d ≤ r-1 := by
          rw [div_le_iff₀ hd', sq]
          exact mul_le_mul_of_nonneg_left (by linarith) hx.le
        linarith
      _ = d - (r-1)^2 / d := by field_simp; ring
      _ ≤ d := sub_le_self _ (by positivity)
  have he : (r-1)^2 / d * d ≤ 1/5 := by
    rw [div_mul_cancel₀ _ hd'.ne']
    nlinarith
  have he' : (r-1)^2 / d * (k : ℝ) ≤ 1/5 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans he
  have hn : 0 ≤ 1 + -((r-1)^2 / d) := by nlinarith [show 0 ≤ (r-1)^2 / d by positivity]
  calc
    (3:ℝ) < 4 * (1 + (k : ℝ) * -((r-1)^2 / d)) := by linarith
    _ ≤ r^k * (1 + -((r-1)^2 / d))^k := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) _) (by norm_num)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (by linarith) hn)
      nlinarith [show 0 ≤ (r-1)^2 / d by positivity]

private theorem pair_bound (x y d m : ℝ) (hs : x+y = 2*m) (hm : 0 < m)
    (hd : 0 ≤ d) : x*y*(1+d/m)^2 ≤ (x+d)*(y+d) := by
  have h : x*y ≤ m^2 := by nlinarith [sq_nonneg (x-y), congrArg (fun z : ℝ => z^2) hs]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*m*d+d^2 by positivity),
    congrArg (fun z : ℝ => z*d*m^2) hs]

private theorem prod_sq (n k : ℕ) :
    (∏ i ∈ range k, ((n:ℝ)+1+i) * ((n:ℝ)+1+↑(k-1-i))) =
    ((k.factorial : ℝ) * (n+k).choose k)^2 := by
  rw [prod_mul_distrib, prod_range_reflect (fun i => (n:ℝ)+1+i), ← sq]
  congr 1
  exact_mod_cast (Nat.ascFactorial_eq_prod_range (n+1) k).symm.trans
    (Nat.ascFactorial_eq_factorial_mul_choose n k)
private theorem decompose (n k d : ℕ) :
    (n+d+k).choose k = (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0),
      (n+k).choose ij.1 * d.choose ij.2) + (n+k).choose k := by
  rw [show n+d+k = n+k+d by omega, Nat.add_choose_eq]
  have hm : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
  rw [← Finset.sum_erase_add _ _ hm]
  simp

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R2_H2_R1.H1 := by
  intro k d hk hd n
  let r := (4:ℝ) ^ (1 / (k:ℝ))
  let m := (n:ℝ) + ((k:ℝ)+1)/2
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (k:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hp : r ^ k = 4 := by
    unfold r
    rw [one_div, Real.rpow_inv_natCast_pow (by norm_num) (by omega)]
  have hm : 0 < m := by unfold m; positivity
  have hu : m ≤ (d:ℝ) / (r-1) + 1 := by
    have hx : r-1 ≤ 1 := by
      have := pow_le_pow_right₀ hr.le (show 2 ≤ k by omega)
      nlinarith
    have he : (d:ℝ) ≤ (d:ℝ) / (r-1) := by
      rw [le_div_iff₀ (by linarith : 0 < r-1)]
      simpa using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) d)
    have ha : 0 ≤ (d:ℝ) / (r-1) - ((k:ℝ)+1)/2 := by linarith
    have hb : (n:ℝ) < (d:ℝ) / (r-1) - ((k:ℝ)+1)/2 + 1 := Nat.ceil_lt_add_one ha
    unfold m
    linarith
  let q := 1 + (d:ℝ)/m
  have hg : 3 < q^k := growth k d m r hk hd' hm hr hp hu
  let f := fun (a i : ℕ) => ((a:ℝ)+1+i) * ((a:ℝ)+1+↑(k-1-i))
  have hprod : (∏ i ∈ range k, f n i * q^2) ≤ ∏ i ∈ range k, f (n+d) i := by
    apply prod_le_prod
    · intro i _
      unfold f
      positivity
    intro i hi
    have hi' := mem_range.mp hi
    have hs : ((n:ℝ)+1+i) + ((n:ℝ)+1+↑(k-1-i)) = 2*m := by
      unfold m
      rw [Nat.cast_sub (by omega : i ≤ k-1), Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      ring
    unfold f q
    push_cast
    refine (pair_bound _ _ d m hs hm (Nat.cast_nonneg d)).trans_eq ?_
    ring
  unfold f at hprod
  rw [prod_mul_distrib, prod_sq, prod_sq, prod_const, card_range, ← pow_mul,
    mul_comm 2 k, pow_mul, ← mul_pow] at hprod
  have ha : 0 < (n+k).choose k := Nat.choose_pos (by omega)
  have ht : (3:ℝ) * (n+k).choose k < ((n+d+k).choose k : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) k.factorial)
    calc
      _ = (k.factorial:ℝ) * (n+k).choose k * 3 := by ring
      _ < (k.factorial:ℝ) * (n+k).choose k * q^k :=
        mul_lt_mul_of_pos_left hg (by positivity)
      _ ≤ _ := le_of_sq_le_sq hprod (by positivity)
  have ht' : 3 * (n+k).choose k < (n+d+k).choose k := by exact_mod_cast ht
  rw [decompose] at ht'
  omega
