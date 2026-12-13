import OMAReductions.R_Erdos288_erdos_288_R5_H1_R1_H2_R2
/-! An elementary Chebyshev estimate using a factorial ratio of period 30. -/

open Finset Real Filter Chebyshev Stirling
open ArithmeticFunction hiding log id
open scoped Topology
noncomputable section

namespace BandEstimate

private def F (n : ℕ) := log (n.factorial : ℝ)
private def A (n : ℕ) := F n - F (n/2) - F (n/3) - F (n/5) + F (n/30)

private lemma fac (n d : ℕ) :
    F (n/d) = ∑ i ∈ Ioc 0 n, (((n/i/d : ℕ) : ℝ) * Λ i) := by
  unfold F
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, log_prod (by intros; positivity)]
  calc
    _ = ∑ j ∈ range (n/d), ∑ i ∈ Ioc 0 n, if i ∣ j+1 then Λ i else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [← vonMangoldt_sum, ← sum_filter]
      congr 1
      ext i
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      have h := (mem_range.mp hj).trans_le (Nat.div_le_self n d)
      exact ⟨fun e => ⟨⟨Nat.pos_of_dvd_of_pos e.1 (by omega),
        (Nat.le_of_dvd (by omega) e.1).trans h⟩, e.1⟩, fun e => ⟨e.2, by omega⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d]

private def K (t : ℕ) : ℝ := t - ((t/2 : ℕ) : ℝ) - ((t/3 : ℕ) : ℝ) -
  ((t/5 : ℕ) : ℝ) + ((t/30 : ℕ) : ℝ)

private lemma kernel (t : ℕ) : 0 ≤ K t ∧ K t ≤ 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 30
    · interval_cases t <;> norm_num [K]
    have e : K t = K (t-30) := by
      unfold K
      rw [show (t-30)/2 = t/2-15 by omega, show (t-30)/3 = t/3-10 by omega,
        show (t-30)/5 = t/5-6 by omega, show (t-30)/30 = t/30-1 by omega]
      simp only [Nat.cast_sub (by omega : 30 ≤ t), Nat.cast_sub (by omega : 15 ≤ t/2),
        Nat.cast_sub (by omega : 10 ≤ t/3), Nat.cast_sub (by omega : 6 ≤ t/5),
        Nat.cast_sub (by omega : 1 ≤ t/30)]
      push_cast
      ring
    rw [e]
    exact ih _ (by omega)

private lemma weights (n : ℕ) :
    A n = ∑ i ∈ Ioc 0 n, K (n/i) * Λ i := by
  have e := fac n 1
  simp only [Nat.div_one] at e
  unfold A
  rw [e, fac, fac, fac, fac, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [K, add_mul, sub_mul]

private lemma lower (n : ℕ) : A n ≤ ψ n := by
  rw [weights, psi, Nat.floor_natCast]
  exact sum_le_sum fun i _ => mul_le_of_le_one_left vonMangoldt_nonneg (kernel _).2

private lemma cut (n d : ℕ) (hd : 0 < d) :
    ψ (↑(n/d : ℕ)) = ∑ i ∈ Ioc 0 n, if d ≤ n/i then Λ i else 0 := by
  rw [psi, Nat.floor_natCast, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Ioc]
  by_cases hi : 0 < i
  · rw [Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le hi, mul_comm d]
    have := Nat.div_le_self n d
    have := Nat.le_div_iff_mul_le (x:=i) (y:=n) hd
    omega
  · simp [hi]

private lemma upper (n : ℕ) :
    ψ n - ψ (↑(n/6 : ℕ)) + ψ (↑(n/7 : ℕ)) - ψ (↑(n/10 : ℕ)) ≤ A n := by
  rw [cut n 6 (by decide), cut n 7 (by decide), cut n 10 (by decide),
    psi, Nat.floor_natCast, weights, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ip, il⟩ := mem_Ioc.mp hi
  have ht : 1 ≤ n/i := (Nat.le_div_iff_mul_le ip).mpr (by simpa)
  generalize n/i = t at *
  have hn : 0 ≤ Λ i := vonMangoldt_nonneg
  by_cases h : t < 10
  · interval_cases t <;> norm_num [K]
  · simp [show 6 ≤ t by omega, show 7 ≤ t by omega, show 10 ≤ t by omega,
      mul_nonneg (kernel t).1 hn]


private lemma limF (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => F (k*n) / n - k * (log n - 1)) atTop (𝓝 (k * log k)) := by
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tk : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  obtain ⟨a, ha, hl⟩ := stirlingSeq_has_pos_limit_a
  have h₁ := ((hl.comp tk).log ha.ne').div_atTop tn
  have h₂ := (tendsto_const_nhds (x := log (2 * k : ℝ))).div_atTop tn
  have h₃ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tn
  have h := ((h₁.add ((h₂.add h₃).const_mul (1/2 : ℝ))).add_const (k * log k : ℝ))
  simp only [zero_add, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, id_eq, log_stirlingSeq_formula, F, Nat.cast_mul]
  rw [← mul_assoc, log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_mul (x := (k : ℝ)) (y := (n : ℝ)) (by positivity) (by positivity), log_exp]
  field_simp
  ring

private def c : ℝ := (30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6) / 30

private lemma cpos : 1/2 < c := by
  have h := log_le_log (by norm_num : (0:ℝ) < 30) (by norm_num : (30:ℝ) ≤ 2^5)
  rw [log_pow] at h
  have e : log 30 = log 2 + log 15 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num at h
  unfold c
  linarith [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 15),
    log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 15)]

private lemma limA :
    Tendsto (fun n : ℕ => A (30*n) / n) atTop (𝓝 (30*c)) := by
  have h := ((((limF 30 (by decide)).sub (limF 15 (by decide))).sub
    (limF 10 (by decide))).sub (limF 6 (by decide))).add (limF 1 (by decide))
  norm_num at h
  unfold c
  convert h using 1
  · funext n
    unfold A
    rw [show 30*n/2 = 15*n by omega, show 30*n/3 = 10*n by omega,
      show 30*n/5 = 6*n by omega, show 30*n/30 = n by omega]
    ring
  · ring


private lemma cp : 0 < c := by linarith [cpos]

private lemma low : ∀ᶠ n : ℕ in atTop, 0.999 * (c*n) ≤ ψ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (limA.eventually
    (Ioi_mem_nhds (show 29.99*c < 30*c by linarith [cp])))
  filter_upwards [eventually_ge_atTop (30*N+100000)] with n hn
  let m := n/30
  have hm : 0 < m := by unfold m; omega
  have h : 29.99*c < A (30*m) / m := hN m (by unfold m; omega)
  have h1 := (lt_div_iff₀ (by positivity : (0:ℝ) < m)).mp h
  have h2 : 999*(n:ℝ) ≤ 29990*m := by exact_mod_cast (show 999*n ≤ 29990*m by unfold m; omega)
  have h3 : 30*m ≤ n := by unfold m; omega
  apply le_trans _ (psi_mono (show ((30*m : ℕ) : ℝ) ≤ n by exact_mod_cast h3))
  apply le_trans _ (lower _)
  linarith [mul_le_mul_of_nonneg_left h2 cp.le]

private def U (r : ℝ) := ∀ᶠ n : ℕ in atTop, ψ n ≤ r * (c*n)

private lemma improve {r s : ℝ} (hr : 0 ≤ r)
    (hs : 1.001 * (0.861 + 4*r/15) ≤ s) (u : U r) : U s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (limA.eventually
    (Iio_mem_nhds (show 30*c < 30.03*c by linarith [cp])))
  obtain ⟨B,hB⟩ := eventually_atTop.1 u
  obtain ⟨D,hD⟩ := eventually_atTop.1 low
  unfold U
  filter_upwards [eventually_ge_atTop (30*(N+B+D+10000))] with n hn
  let m := n/30+1
  have hm : 0 < m := by unfold m; omega
  have h : A (30*m) / m < 30.03*c := hN m (by unfold m; omega)
  have ha := (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp h
  have h6 := hB (5*m) (by unfold m; omega)
  have h10 := hB (3*m) (by unfold m; omega)
  have h7 := hD (30*m/7) (by unfold m; omega)
  have t := upper (30*m)
  rw [show 30*m/6 = 5*m by omega, show 30*m/10 = 3*m by omega] at t
  have e : 421*(m:ℝ) ≤ 100*↑(30*m/7 : ℕ) := by
    exact_mod_cast (show 421*m ≤ 100*(30*m/7) by unfold m; omega)
  have z := mul_le_mul_of_nonneg_left e cp.le
  have h3 : n ≤ 30*m := by unfold m; omega
  apply le_trans (psi_mono (show (n : ℝ) ≤ ↑(30*m : ℕ) by exact_mod_cast h3))
  have q : 30000*(m:ℝ) ≤ 1001*n := by
    have q1 : 30*(m:ℝ) ≤ n+30 := by exact_mod_cast (show 30*m ≤ n+30 by unfold m; omega)
    have q0 : 30*((N:ℝ)+B+D+10000) ≤ n := by exact_mod_cast hn
    have q2 : (30000:ℝ) ≤ n := by
      linarith only [q0, Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) D]
    linarith only [q1,q2]
  have hc := cp
  calc
    _ ≤ (0.861 + 4*r/15) * (c*(30*m)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat] at h6 h10
      rw [Nat.cast_mul (5:ℕ), Nat.cast_mul (3:ℕ), Nat.cast_ofNat, Nat.cast_ofNat] at t
      linarith [show 0 ≤ c*m by positivity]
    _ ≤ 1.001 * (0.861 + 4*r/15) * (c*n) := by
      linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ (0.861 + 4*r/15)*c by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)


private lemma high : U 1.19 := by
  have init : U 16 := by
    unfold U
    filter_upwards with n
    apply (psi_le_const_mul_self (Nat.cast_nonneg n)).trans
    rw [← mul_assoc]
    have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    exact mul_le_mul_of_nonneg_right (by linarith [cpos]) (Nat.cast_nonneg n)
  have a : U 5.2 := improve (by norm_num) (by norm_num) init
  have b : U 2.26 := improve (by norm_num) (by norm_num) a
  have d : U 1.47 := improve (by norm_num) (by norm_num) b
  have e : U 1.26 := improve (by norm_num) (by norm_num) d
  have f : U 1.20 := improve (by norm_num) (by norm_num) e
  exact improve (by norm_num) (by norm_num) f


private lemma band (b : ℕ) :
    θ b = θ (↑(b/3 : ℕ)) + log (↑(∏ p ∈ (Ioc (b/3) b).filter Nat.Prime, p) : ℝ) := by
  have hp : ∀ p ∈ (Ioc (b/3) b).filter Nat.Prime, (p : ℝ) ≠ 0 := by
    intro p h
    exact_mod_cast (mem_filter.mp h).2.ne_zero
  rw [theta, theta, Nat.floor_natCast, Nat.floor_natCast, Nat.cast_prod, log_prod hp,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (b/3)) (Nat.div_le_self b 3), filter_union,
    sum_union]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc_of_le le_rfl)

end BandEstimate

open BandEstimate

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R5_H1_R1_H2_R2.H1 := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  obtain ⟨N,hN⟩ := eventually_atTop.1 high
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1000*C))
  apply eventually_atTop.1
  filter_upwards [low, hs, eventually_ge_atTop (3*N)] with b hl hb hn
  change 1000*C ≤ √(b:ℝ) at hb
  have err : ψ b - θ b ≤ 0.001*b := by
    linarith [hC b, mul_le_mul_of_nonneg_right hb (sqrt_nonneg (b:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg b)]
  have hu := (theta_le_psi _).trans (hN (b/3) (by omega))
  have hd : 3 * (↑(b/3 : ℕ) : ℝ) ≤ b := by exact_mod_cast (show 3*(b/3) ≤ b by omega)
  have hq : 0 < ∏ p ∈ (Ioc (b/3) b).filter Nat.Prime, p :=
    prod_pos fun p h => (mem_filter.mp h).2.pos
  have hp := Nat.lcmUpto_pos b
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_pow,
    ← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, ← psi_eq_log_lcmUpto]
  simp only [Nat.cast_ofNat]
  linarith [band b, mul_le_mul_of_nonneg_left hd cp.le,
    mul_le_mul_of_nonneg_right cpos.le (Nat.cast_nonneg (α := ℝ) b), Nat.cast_nonneg (α := ℝ) b]

