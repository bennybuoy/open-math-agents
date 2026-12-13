import OMAReductions.R_Erdos420_erdos_420_parts_ii_R1_H2_R1

open Filter Finset Real

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R1_H2_R1.H2 := by
  intro b k hk C η hC hη
  let n := b.card + 2
  have hl : Tendsto (fun X : ℕ ↦ log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun X : ℕ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (log (4 * (k : ℝ)))),
    ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2 * C * 4 ^ n / η)),
    ((tendsto_exp_div_pow_atTop (n+1)).comp ht).eventually
      (eventually_ge_atTop (C * 4 ^ (n+1) / η))] with X hx hL hkL ht1 ht2 he
  let L := log X
  let t := log L
  let H := ⌊L ^ 2⌋₊ + 1
  let A := 1 + log H
  let B := ⌊t ^ (n+1)⌋₊ + 1
  let S := ⌊log (↑(4*k*X) : ℝ)⌋₊ + 1
  change 2 ≤ L at hL
  change 1 ≤ t at ht1
  have lp : 0 < L := by linarith
  have tp : 0 < t := by linarith
  have ap : 0 < A := by
    have hh : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by unfold H; omega)
    exact add_pos_of_pos_of_nonneg one_pos (log_nonneg hh)
  have ha : A ≤ 4 * t := by
    have hh : (H : ℝ) ≤ L ^ 3 := by
      unfold H
      push_cast
      have h2 : 1 ≤ L ^ 2 := by nlinarith
      nlinarith [Nat.floor_le (sq_nonneg L), mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
    have h := log_le_log (by unfold H; positivity) hh
    rw [log_pow] at h
    norm_num at h
    unfold A
    change log H ≤ 3 * t at h
    linarith
  have hs : (S : ℝ) ≤ 2 * (1 + L) := by
    have xp : 0 < (X : ℝ) := by exact_mod_cast hx
    have h : (1 : ℝ) ≤ ↑(4*k*X) := by exact_mod_cast (show 1 ≤ 4*k*X by exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hk) hx))
    have f := Nat.floor_le (log_nonneg h)
    unfold S
    rw [Nat.cast_add, Nat.cast_one]
    apply le_trans (add_le_add_left f 1)
    push_cast
    rw [log_mul (by positivity) xp.ne']
    unfold L
    linarith
  have hfirst : 2 * C * A ^ n ≤ η * B := by
    change 2 * C * 4 ^ n / η ≤ t at ht2
    have hb : t ^ (n+1) ≤ (B : ℝ) := by
      unfold B
      push_cast
      exact (Nat.lt_floor_add_one _).le
    calc
      _ ≤ 2 * C * (4*t)^n := by gcongr
      _ = (2 * C * 4^n) * t^n := by rw [mul_pow]; ring
      _ ≤ (t * η) * t^n := by exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp ht2) (by positivity)
      _ = η * t^(n+1) := by ring
      _ ≤ _ := by gcongr
  have hsecond : C * A ^ (n+1) ≤ η * (1 + L) := by
    change C * 4 ^ (n+1) / η ≤ exp t / t^(n+1) at he
    rw [show exp t = L from exp_log lp] at he
    calc
      _ ≤ C * (4*t)^(n+1) := by gcongr
      _ = (C * 4^(n+1) / η * t^(n+1)) * η := by field_simp; ring
      _ ≤ L * η := by gcongr; exact (le_div_iff₀ (by positivity)).mp he
      _ ≤ _ := by nlinarith
  intro d hd g hg hgd
  have dp : (0 : ℝ) < d := by exact_mod_cast hg.trans_le hgd
  change ((↑(S / g + 1) : ℝ) * (C * (A^n / (1+L)) * g / d)) ≤
    η * ((B : ℝ) / d + 1 / A)
  have hc : (↑(S / g + 1) : ℝ) * g ≤ (S : ℝ) + d := by
    exact_mod_cast (show (S / g + 1) * g ≤ S + d by
      rw [add_mul, one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self S g) hgd)
  field_simp
  rw [pow_succ] at hsecond
  calc
    _ = (↑(S / g + 1) * (g : ℝ)) * (C * A^n * A) := by ring
    _ ≤ (2 * (1+L) + d) * (C * A^n * A) := by gcongr; linarith
    _ = (2*C*A^n) * ((1+L)*A) + (C*(A^n*A))*d := by ring
    _ ≤ (η * B) * ((1+L)*A) + (η*(1+L))*d := by gcongr
    _ = _ := by ring
