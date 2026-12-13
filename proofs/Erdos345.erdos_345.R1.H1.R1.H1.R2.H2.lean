import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R2

/-! A Chebyshev factorial ratio supplies enough primes for a fixed-size
subset construction. All logarithms are natural. -/

open Finset Filter Real Stirling
namespace DivisorEstimate

lemma smallLog : ∀ᶠ x : ℝ in atTop, log x ≤ x / 100000 := by
  filter_upwards [isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/100000 by norm_num),
    eventually_ge_atTop 0] with x h hx
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hx] at h
  linarith [le_abs_self (log x)]

lemma ratioDvd (a : ℕ) :
    (30*a).factorial * a.factorial ∣
      Nat.lcmUpto (30*a) * (15*a).factorial * (10*a).factorial * (6*a).factorial := by
  apply (Nat.factorization_le_iff_dvd (by positivity)
    (by have := Nat.lcmUpto_pos (30*a); positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have hl := Nat.lcmUpto_pos (30*a)
    repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.factorization_lcmUpto _ hp]
    let b := Nat.log p (30*a) + 1
    have hf (m : ℕ) (hm : m ≤ 30*a) :
        m.factorial.factorization p = ∑ i ∈ Ico 1 b, m / p^i :=
      Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right hm))
    have hb : Nat.log p (30*a) = ∑ _i ∈ Ico 1 b, 1 := by simp [b]
    rw [hf _ le_rfl, hf a (by omega), hf (15*a) (by omega), hf (10*a) (by omega),
      hf (6*a) (by omega), hb, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    let u := 30*a / p^i
    have he (m c : ℕ) (h : m*c = 30) : m*a / p^i = u / c := by
      dsimp [u]
      rw [Nat.div_div_eq_div_mul, mul_comm (p^i), ← Nat.div_div_eq_div_mul,
        ← h, mul_right_comm m c a, Nat.mul_div_cancel _ (by by_contra! hc; simp_all)]
    rw [he 15 2 rfl, he 10 3 rfl, he 6 5 rfl,
      show a / p^i = u / 30 by simpa using he 1 30 rfl]
    change u + u / 30 ≤ 1 + u / 2 + u / 3 + u / 5
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma factApprox : ∀ᶠ a : ℕ in atTop, ∀ c : ℕ, 1 ≤ c → c ≤ 30 →
    |log ((c*a).factorial : ℝ) - (c:ℝ)*a*(log c + log a - 1)| ≤ a / 1000 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 smallLog
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 10000] with a ha ha' c hc hc'
  have hn : 0 < c*a := by positivity
  have hn' : (a:ℝ) ≤ ↑(c*a) := by exact_mod_cast Nat.le_mul_of_pos_left a hc
  have hmax : (↑(c*a):ℝ) ≤ 30*a := by exact_mod_cast Nat.mul_le_mul_right a hc'
  have hsmall := hB _ (ha.trans hn')
  have hpos : 0 ≤ log (stirlingSeq (c*a)) :=
    log_nonneg ((Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])).trans
      (sqrt_pi_le_stirlingSeq hn.ne'))
  have hup : log (stirlingSeq (c*a)) ≤ 1 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hm]
    refine (log_stirlingSeq'_antitone (Nat.zero_le m)).trans ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, stirlingSeq_one]
    rw [log_div (by positivity) (by positivity), log_exp]
    exact sub_le_self _ (log_nonneg (one_le_sqrt.mpr (by norm_num)))
  rw [log_stirlingSeq_formula, log_div (by positivity) (by positivity), log_exp,
    log_mul (by norm_num) (by positivity)] at hpos hup
  have hnon := log_nonneg (show (1:ℝ) ≤ ↑(c*a) by exact_mod_cast hn)
  have ha0 : (10000:ℝ) ≤ a := by exact_mod_cast ha'
  push_cast at *
  rw [log_mul (by positivity) (by positivity)] at hpos hup hsmall hnon
  rw [abs_le]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

set_option maxRecDepth 4000 in
lemma primeConst :
    27.58 ≤ 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 := by
  have h := log_le_log (show (0:ℝ) < 2^199 * 15^75 * 10^50 * 6^30 by positivity)
    (show (2:ℝ)^199 * 15^75 * 10^50 * 6^30 ≤ 30^150 by norm_num)
  repeat rw [log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  linarith [log_two_gt_d9]

lemma chooseConst : 3.35 ≤ 5*log 5 - 2*log 2 - 3*log 3 := by
  have h := log_le_log (show (0:ℝ) < 2^41 * 3^18 by positivity)
    (show (2:ℝ)^41 * 3^18 ≤ 5^30 by norm_num)
  rw [log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  linarith [log_two_gt_d9]

lemma primeBound : ∀ᶠ a : ℕ in atTop,
    27.57 * (a:ℝ) ≤ (Nat.primeCounting (30*a):ℝ) * log ↑(30*a) := by
  filter_upwards [factApprox] with a ha
  refine le_trans ?_ (Chebyshev.psi_le_primeCounting_mul_log (30*a))
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hl := Nat.lcmUpto_pos (30*a)
  have h := log_le_log (by positivity)
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (by positivity) (ratioDvd a)))
  simp only [Nat.cast_mul] at h
  repeat rw [log_mul (by positivity) (by positivity)] at h
  have h30 := (abs_le.mp (ha 30 (by decide) (by decide))).1
  have h1 := (abs_le.mp (ha 1 (by decide) (by decide))).1
  have h15 := (abs_le.mp (ha 15 (by decide) (by decide))).2
  have h10 := (abs_le.mp (ha 10 (by decide) (by decide))).2
  have h6 := (abs_le.mp (ha 6 (by decide) (by decide))).2
  norm_num only [Nat.cast_ofNat, Nat.cast_one, log_one, one_mul] at h30 h1 h15 h10 h6
  linarith [mul_le_mul_of_nonneg_right primeConst (Nat.cast_nonneg (α := ℝ) a),
    Nat.cast_nonneg (α := ℝ) a]

lemma entropy : ∀ᶠ t : ℕ in atTop,
    789 * (t:ℝ) ≤ log ((Nat.choose (1180*t) (472*t)):ℝ) := by
  have ht : Tendsto (fun t : ℕ => 236*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (by decide : 0 < 236)) tendsto_id
  filter_upwards [ht.eventually factApprox] with t ha
  let a := 236*t
  have h5 := (abs_le.mp (ha 5 (by decide) (by decide))).1
  have h2 := (abs_le.mp (ha 2 (by decide) (by decide))).2
  have h3 := (abs_le.mp (ha 3 (by decide) (by decide))).2
  have hle : 2*a ≤ 5*a := by omega
  have hc := Nat.choose_pos hle
  have h := congrArg (fun x : ℕ => log (x:ℝ)) (Nat.choose_mul_factorial_mul_factorial hle)
  rw [show 5*a - 2*a = 3*a by omega, Nat.cast_mul, Nat.cast_mul,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  rw [show 1180*t = 5*a by unfold a; omega, show 472*t = 2*a by unfold a; omega]
  change 789 * (t:ℝ) ≤ _
  have he : (a:ℝ) = 236*t := by simp [a]
  have hh := mul_le_mul_of_nonneg_right chooseConst (Nat.cast_nonneg (α := ℝ) a)
  dsimp only [a] at *
  push_cast at *
  linarith [Nat.cast_nonneg (α := ℝ) t]

lemma scales : ∀ᶠ x : ℝ in atTop, ∃ t : ℕ,
    0 < t ∧ 10000000 ≤ log x ∧ (t:ℝ) * log x ≤ x ∧
    x ≤ 1.0001 * t * log x ∧ 0.999 * log x ≤ log t ∧
    log (1300*x) ≤ 1.0002 * log x := by
  filter_upwards [smallLog, tendsto_log_atTop.eventually smallLog,
    tendsto_log_atTop.eventually (eventually_ge_atTop 10000000),
    eventually_ge_atTop 1] with x hx hy hbig hx1
  have hxp : 0 < x := by linarith
  have hyp : 0 < log x := by linarith
  let t := ⌊x / log x⌋₊
  have hlow : (t:ℝ)*log x ≤ x := (le_div_iff₀ hyp).mp (Nat.floor_le (by positivity))
  have hhigh : x < ((t:ℝ)+1)*log x := (div_lt_iff₀ hyp).mp (Nat.lt_floor_add_one _)
  have ht : 0 < (t:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (t:ℝ)*log x) hyp.le
  refine ⟨t,by exact_mod_cast ht,hbig,hlow,by linarith,?_,?_⟩
  · have h := log_le_log hxp (show x ≤ (t:ℝ)* (2*log x) by linarith)
    rw [log_mul ht.ne' (by positivity), log_mul (by norm_num) hyp.ne'] at h
    linarith [log_two_lt_d9]
  · rw [log_mul (by norm_num) hxp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1300)]

lemma pool {x : ℝ} (hx : 100 ≤ x) {t : ℕ} (ht : 0 < t)
    (hl : (t:ℝ)*log x ≤ x) (hu : log (1300*x) ≤ 1.0002 * log x)
    (ha : 27.57 * (⌊43*x⌋₊:ℝ) ≤ (Nat.primeCounting (30*⌊43*x⌋₊):ℝ) *
      log ↑(30*⌊43*x⌋₊)) (p : ℕ) :
    ∃ S : Finset ℕ, S.card = 1180*t ∧
      ∀ q ∈ S, Nat.Prime q ∧ q ≠ p ∧ t ≤ q ∧ (q:ℝ) ≤ 1300*x := by
  let a := ⌊43*x⌋₊
  have hxp : 0 < x := by linarith
  have hN : (↑(30*a):ℝ) ≤ 1300*x := by
    push_cast
    unfold a
    linarith [Nat.floor_le (show 0 ≤ 43*x by positivity)]
  have ha' : 43*x < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hap : 0 < (a:ℝ) := by linarith
  have hlog := (log_le_log (show (0:ℝ) < ↑(30*a) by push_cast; positivity) hN).trans hu
  have hcard : 1183*t ≤ (Nat.primesLE (30*a)).card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    have hh := ha.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    have hy := log_pos (show 1 < x by linarith)
    have : 1183*(t:ℝ) ≤ (Nat.primeCounting (30*a):ℝ) := by
      apply le_of_mul_le_mul_right _ hy
      change 27.57 * (a:ℝ) ≤ (Nat.primeCounting (30*a):ℝ) * _ at hh
      linarith
    exact_mod_cast this
  let P := Nat.primesLE (30*a)
  have hsize : 1180*t ≤ ((P \ range t).erase p).card := by
    have h := card_le_card_sdiff_add_card (s := P) (t := range t)
    rw [card_range] at h
    have := pred_card_le_card_erase (a := p) (s := P \ range t)
    change 1183*t ≤ P.card at hcard
    omega
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hsize
  refine ⟨S,hc,fun q hq => ?_⟩
  obtain ⟨hne,hm⟩ := mem_erase.mp (hS hq)
  obtain ⟨hpr,hq'⟩ := mem_sdiff.mp hm
  exact ⟨Nat.prime_of_mem_primesLE hpr,hne,le_of_not_gt (mt mem_range.mpr hq'),
    (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hpr)).trans hN⟩

def primeProduct (S : Finset ℕ) := ∏ q ∈ S, q

lemma arithmetic (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q) :
    (primeProduct S).divisors.card = 2^S.card ∧ primeProduct S ≤ 2^S.card * (primeProduct S).totient := by
  induction S using Finset.induction_on with
  | empty => simp [primeProduct]
  | @insert p S hp ih =>
    have pp := hs p (mem_insert_self _ _)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (primeProduct S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes pp (hS q hq)).2 (by rintro rfl; contradiction)
    obtain ⟨h1,h2⟩ := ih hS
    rw [show primeProduct (insert p S) = p * primeProduct S by simp [primeProduct,hp], card_insert_of_notMem hp,
      hcop.card_divisors_mul, h1, pp.divisors, Nat.totient_mul hcop, Nat.totient_prime pp, pow_succ]
    constructor
    · simp [Ne.symm pp.ne_one,mul_comm]
    · calc
        _ ≤ (2*(p-1)) * (2^S.card * (primeProduct S).totient) :=
          Nat.mul_le_mul (by have := pp.two_le; omega) h2
        _ = _ := by ring

lemma productBounds {x : ℝ} (_hx : 0 ≤ x) {t : ℕ} (ht : 0 < t)
    (hl : (t:ℝ)*log x ≤ x) (hh : x ≤ 1.0001 * t * log x)
    (hlo : 0.999 * log x ≤ log t) (hu : log (1300*x) ≤ 1.0002 * log x)
    {S : Finset ℕ} (hs : ∀ q ∈ S, Nat.Prime q ∧ q ≠ (0:ℕ) ∧ t ≤ q ∧ (q:ℝ) ≤ 1300*x)
    {c : ℕ} (hc : S.card = c*t) :
    0 < primeProduct S ∧ (c:ℝ)*0.998*x ≤ log (primeProduct S) ∧ log (primeProduct S) ≤ c*1.0002*x := by
  have hp : 0 < primeProduct S := prod_pos fun q hq => (hs q hq).1.pos
  refine ⟨hp,?_⟩
  unfold primeProduct
  rw [Nat.cast_prod, log_prod (fun q hq => Nat.cast_ne_zero.mpr (hs q hq).2.1)]
  have h1 : ∑ _q ∈ S, (0.999 * log x) ≤ ∑ q ∈ S, log (q:ℝ) :=
    sum_le_sum fun q hq => hlo.trans (log_le_log (by positivity)
      (Nat.cast_le.mpr (hs q hq).2.2.1))
  have h2 : ∑ q ∈ S, log (q:ℝ) ≤ ∑ _q ∈ S, (1.0002 * log x) :=
    sum_le_sum fun q hq => (log_le_log (by have := (hs q hq).1.pos; positivity)
      (hs q hq).2.2.2).trans hu
  simp only [sum_const, nsmul_eq_mul, hc, Nat.cast_mul] at h1 h2
  have hn := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) c)
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) c)
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) _hx]

lemma largePhi {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hl : (t:ℝ)*log (log n) ≤ log n) (hy : 10000000 ≤ log (log n))
    {S : Finset ℕ} (hs : ∀ q ∈ S, Nat.Prime q) (hc : S.card = 472*t)
    (hd : n^470 ≤ primeProduct S) :
    2 * n^460 * ((primeProduct S).divisors.card + 2) ≤ (primeProduct S).totient := by
  obtain ⟨h1,h2⟩ := arithmetic S hs
  rw [h1,hc]
  rw [hc] at h2
  let b := 2^(472*t)
  have hb : 1 ≤ b := by change 0 < b; unfold b; positivity
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b from hb)
  refine le_trans ?_ h2
  calc
    b * (2*n^460*(b+2)) ≤ b * (2*n^460*(3*b)) := by gcongr; omega
    _ = 6 * n^460 * b^2 := by ring
    _ ≤ n^470 := by
      unfold b
      suffices (6:ℝ) * (n:ℝ)^460 * ((2:ℝ)^(472*t))^2 ≤ (n:ℝ)^470 by exact_mod_cast this
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_pow, log_pow]
      push_cast
      have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
      linarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) t),
        mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) t),
        log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
    _ ≤ _ := hd

lemma size {x : ℝ} (hx : 1 ≤ x) {t : ℕ} (ht : 0 < t)
    (hlo : 0.999 * log x ≤ log t)
    (he : 789 * (t:ℝ) ≤ log ((Nat.choose (1180*t) (472*t)):ℝ)) :
    2 * (⌊x⌋₊ + 1)^2 * ⌈exp (780*t)⌉₊ < Nat.choose (1180*t) (472*t) := by
  have hxp : 0 < x := by linarith
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (↑⌊x⌋₊:ℝ)+1 ≤ 2*x := by linarith [Nat.floor_le hxp.le]
  have h2 : (↑⌈exp (780*t)⌉₊:ℝ) ≤ 2*exp (780*t) := by
    linarith [Nat.ceil_lt_add_one (exp_pos (780*t)).le,
      Real.one_le_exp (show (0:ℝ) ≤ 780*t by positivity)]
  have hc := Nat.choose_pos (show 472*t ≤ 1180*t by omega)
  suffices (2:ℝ)*(↑⌊x⌋₊+1)^2*↑⌈exp (780*t)⌉₊ < (Nat.choose (1180*t) (472*t):ℝ) by
    exact_mod_cast this
  calc
    _ ≤ 2*(2*x)^2*(2*exp (780*t)) := by gcongr
    _ < _ := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      repeat rw [log_mul (by positivity) (by positivity)]
      rw [log_pow, log_mul (by positivity) (by positivity), log_exp]
      push_cast
      linarith [log_two_lt_d9, log_le_sub_one_of_pos (show (0:ℝ) < t by positivity)]

end DivisorEstimate

open DivisorEstimate

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R2.H2 := by
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => ⌊43*log (n:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlog.const_mul_atTop (by norm_num : (0:ℝ) < 43))
  obtain ⟨T,hT⟩ := eventually_atTop.1 entropy
  unfold OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R2.H2
  filter_upwards [hlog.eventually scales, ha.eventually primeBound,
    hlog.eventually (eventually_ge_atTop 100), eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (2*(T:ℝ)))]
    with n hscale hprime hx hn hT'
  change 100 ≤ log n at hx
  change 2*(T:ℝ) ≤ log (log n) at hT'
  obtain ⟨t,ht,hy,hl,hh,hlo,hu⟩ := hscale
  have htT : T ≤ t := by
    have : (T:ℝ) ≤ t := by
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < t by positivity), Nat.cast_nonneg (α := ℝ) T]
    exact_mod_cast this
  intro p pp
  obtain ⟨S,hc,hs⟩ := pool hx ht hl hu hprime p
  have hx0 : 0 < log n := by linarith
  have hn0 : 0 < n := hn
  have hpr (A : Finset ℕ) (hA : A ⊆ S) : ∀ q ∈ A, Nat.Prime q :=
    fun q hq => (hs q (hA hq)).1
  have bounds (A : Finset ℕ) (hA : A ⊆ S) (c : ℕ) (ha' : A.card = c*t) :=
    productBounds hx0.le ht hl hh hlo hu (S := A) (fun q hq =>
      ⟨(hs q (hA hq)).1,(hs q (hA hq)).1.ne_zero,(hs q (hA hq)).2.2⟩) ha'
  obtain ⟨hk,hkl,hku⟩ := bounds S (Subset.refl _) 1180 hc
  push_cast at hkl hku
  have hnk : n ≤ primeProduct S := by
    have := (log_le_log_iff (show (0:ℝ) < n by positivity)
      (show (0:ℝ) < primeProduct S by positivity)).mp (by linarith)
    exact_mod_cast this
  let U := S.powersetCard (472*t)
  refine ⟨primeProduct S,⌈exp (780*t)⌉₊,U.image primeProduct,hnk,?_,?_,?_⟩
  · refine le_trans (exp_le_exp.mpr ?_) (Nat.le_ceil _)
    have hden : log (log n) ≤ log (log (primeProduct S)) :=
      log_le_log hx0 (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < log (log (primeProduct S)))).mpr
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℝ) t)]
  · have hinj : Set.InjOn primeProduct (U : Set (Finset ℕ)) := by
      intro A hA B hB he
      have hf := congrArg Nat.primeFactors he
      unfold primeProduct at hf
      rw [Nat.primeFactors_prod (hpr A (mem_powersetCard.mp hA).1),
        Nat.primeFactors_prod (hpr B (mem_powersetCard.mp hB).1)] at hf
      exact hf
    rw [card_image_of_injOn hinj, show U.card = Nat.choose (1180*t) (472*t) by
      simp [U,card_powersetCard,hc]]
    exact DivisorEstimate.size (by linarith) ht hlo (hT t htT)
  · intro d hd
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hd
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
    obtain ⟨hdp,hdl,hdu⟩ := bounds A hsub 472 hcard
    push_cast at hdl hdu
    have hmin : n^470 ≤ primeProduct A := by
      suffices (n:ℝ)^470 ≤ primeProduct A by exact_mod_cast this
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      push_cast
      linarith
    have hmem (q : ℕ) (hq : Nat.Prime q) (hdq : q ∣ primeProduct A) : q ∈ S := by
      apply hsub
      have hm := hq.mem_primeFactors hdq hdp.ne'
      unfold primeProduct at hm
      rwa [Nat.primeFactors_prod (hpr A hsub)] at hm
    refine ⟨⟨hmin,?_,fun q hq hdq => (hs q (hmem q hq hdq)).2.2.2⟩,
      prod_dvd_prod_of_subset A S (fun q => q) hsub,
      fun h => (hs p (hmem p pp h)).2.1 rfl,largePhi hn0 ht hl hy (hpr A hsub) hcard hmin⟩
    suffices (primeProduct A:ℝ) ≤ (n:ℝ)^473 by exact_mod_cast this
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith
