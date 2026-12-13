import OMAReductions.R_Erdos467_erdos_467_R1_H2_R1

/-! A dyadic prime count via central binomial coefficients. -/
open Nat Finset Filter Erdos467

private lemma carry_dvd {p a b : ℕ} (hp : p.Prime) (h : p ≤ a % p + b % p) :
    p ∣ (a+b).choose b := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose' hp (show Nat.log p (a+b) < Nat.log p (a+b) + 2 by omega)]
  exact ne_of_gt (Finset.card_pos.mpr ⟨1, mem_filter.mpr
    ⟨mem_Ico.mpr (by omega), by simpa [add_comm] using h⟩⟩)

-- The two binomial coefficients cover all primes between m and 6m.
private lemma sixfold_primorial (m : ℕ) : primorial (6*m) ≤ 2^(11*m) := by
  have hd : primorial (6*m) ∣ primorial m * ((3*m+3*m).choose (3*m)) *
      ((2*m+m).choose m) := by
    apply prod_primes_dvd _ (fun _ hk => (mem_filter.mp hk).2.prime)
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    rw [mem_range] at hr
    by_cases h : p ≤ m
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h) _) _
    by_cases h3 : 3*m < p
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_choose (by omega)
        (by omega) (by omega)) _) _
    by_cases h2 : 2*m < p
    · exact dvd_mul_of_dvd_right (hp.dvd_choose (by omega) (by omega) (by omega)) _
    by_cases hc : 2*p ≤ 3*m
    · apply dvd_mul_of_dvd_right
      apply carry_dvd hp
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*m), Nat.mod_eq_of_lt (by omega : 2*m-p < p),
        Nat.mod_eq_of_lt (by omega : m < p)]
      omega
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply carry_dvd hp
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ 3*m), Nat.mod_eq_of_lt (by omega : 3*m-p < p)]
    omega
  refine (Nat.le_of_dvd (mul_pos (mul_pos (primorial_pos _) (choose_pos (by omega)))
    (choose_pos (by omega))) hd).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul (primorial_le_four_pow _) (choose_le_two_pow _ _))
    (choose_le_two_pow _ _)).trans ?_
  rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by omega))

private lemma bin_bound (n : ℕ) (hn : 4 ≤ n) :
    4^n ≤ (2*n)^(Nat.sqrt (2*n)+1+((primesUpTo (2*n)).filter (n < ·)).card) *
      2^(11*(n/9+1)) := by
  let S := primesLE (2*n)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have he : n.centralBinom = ∏ p ∈ S, f p := by
    refine n.prod_pow_factorization_centralBinom.symm.trans (Finset.prod_filter_of_ne ?_).symm
    intro p _ h
    by_contra hh
    exact h (by rw [factorization_eq_zero_of_not_prime _ hh, pow_zero])
  have aux (T : Finset ℕ) : ∏ p ∈ T, f p ≤ (2*n)^T.card := by
    rw [← Finset.prod_const]
    exact prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
  have hs : (S.filter (· ≤ Nat.sqrt (2*n))).card ≤ Nat.sqrt (2*n) := by
    refine (card_le_card (t := Icc 1 (Nat.sqrt (2*n))) ?_).trans (by simp)
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(prime_of_mem_primesLE h).pos,h'⟩
  have hu : (S.filter (n < ·)).card ≤ ((primesUpTo (2*n)).filter (n < ·)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    obtain ⟨hl,hp⟩ := mem_primesLE.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hl⟩,hp⟩,h'⟩
  let T := (S.filter (fun p => ¬ n < p)).filter (fun p => ¬ p ≤ Nat.sqrt (2*n))
  have ht : ∏ p ∈ T, f p ≤ 2^(11*(n/9+1)) := by
    refine le_trans ?_ (sixfold_primorial (n/9+1))
    rw [← prod_filter_of_ne (s := T) (p := fun p => p ≤ 6*(n/9+1)) (by
      intro p hp h
      have := (mem_filter.mp (mem_filter.mp hp).1).2
      by_contra hh
      apply h
      unfold f
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega : 2 < n) (by omega) (by omega),
        pow_zero])]
    refine (prod_le_prod' (g := fun p => p) ?_).trans
      (prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_lt.le))
    · intro p hp
      have h := mem_filter.mp (mem_filter.mp hp).1
      exact (pow_right_mono₀ (prime_of_mem_primesLE (mem_filter.mp h.1).1).one_lt.le
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h.2)))).trans (pow_one p).le
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp h).1).1⟩
  refine (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans ?_
  rw [he, ← prod_filter_mul_prod_filter_not S (n < ·),
    ← prod_filter_mul_prod_filter_not (S.filter (fun p => ¬ n < p)) (· ≤ Nat.sqrt (2*n)),
    pow_add, pow_succ]
  have hv := (card_le_card (Finset.filter_subset_filter (· ≤ Nat.sqrt (2*n))
    (filter_subset (fun p => ¬ n < p) S))).trans hs
  rw [← mul_assoc, ← mul_assoc, mul_comm ((2*n)^Nat.sqrt (2*n)) (2*n),
    mul_right_comm (2*n)]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
    ((aux _).trans (Nat.pow_le_pow_right (by omega) hu)))
    ((aux _).trans (Nat.pow_le_pow_right (by omega) hv))) ht

open Real

private lemma dyadic_count : ∀ᶠ n : ℕ in atTop,
    n.primeCounting ≤ 3 * ((primesUpTo (2*n)).filter (n < ·)).card := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (↑(2*n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
      (fun n => by simp [id]; omega) tendsto_id)
  filter_upwards [eventually_ge_atTop 1000,
    tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (show 0 < Real.log 2 / 20 by positivity)),
    ht.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
      (show 0 < Real.log 2 / 200 by positivity)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (20 * Real.log 2))] with n hn hp he hg
  let c := ((primesUpTo (2*n)).filter (n < ·)).card
  change n.primeCounting ≤ 3*c
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  change 20 * Real.log 2 ≤ Real.log n at hg
  have hlog : 0 < Real.log n := by linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [Nat.floor_natCast, h4, le_div_iff₀ hlog] at hp
  have hL : Real.log (2*n) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) hn0.ne'
  have hpos : 0 ≤ Real.log (2*n) := by linarith
  simp only [Nat.cast_mul, Nat.cast_ofNat, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg hpos, abs_of_nonneg (Real.sqrt_nonneg _)] at he
  have hs : (↑(Nat.sqrt (2*n)) : ℝ) + 1 ≤ 2 * Real.sqrt (2*n) := by
    have h := Real.nat_sqrt_le_real_sqrt (a := 2*n)
    push_cast at h
    have h1 : 1 ≤ Real.sqrt (2*n) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    linarith
  have herr := mul_le_mul hs he hpos (by positivity)
  rw [show 2 * Real.sqrt (2*n) * (Real.log 2 / 200 * Real.sqrt (2*n)) =
      Real.log 2 * n / 50 by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
        ring] at herr
  have hb : (4:ℝ)^n ≤ (2*n : ℝ)^(Nat.sqrt (2*n)+1+c) * 2^(11*(n/9+1)) := by
    exact_mod_cast bin_bound n (by omega)
  have hb' := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, h4] at hb'
  push_cast at hb'
  have hd : (↑(n/9 : ℕ) : ℝ)*9 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 9
  by_contra! hc
  have hc' : 3*(c:ℝ) < n.primeCounting := by exact_mod_cast hc
  have hu := mul_lt_mul_of_pos_right hc' hlog
  have hv := mul_le_mul_of_nonneg_left (show Real.log (2*n) ≤ 21/20 * Real.log n by
    linarith) (Nat.cast_nonneg (α := ℝ) c)
  linarith only [hb', herr, hu, hv, hp, mul_le_mul_of_nonneg_right hd hl.le,
    mul_le_mul_of_nonneg_left hn' hl.le, hl]

theorem OMA.solution : OMA.R_Erdos467_erdos_467_R1_H2_R1.H2 := by
  have ht : Tendsto (fun x : ℕ => x / 2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b)).mono fun x hx => by omega
  filter_upwards [ht.eventually dyadic_count] with x hx
  let n := x/2
  change n.primeCounting ≤ 3 * ((primesUpTo (2*n)).filter (n < ·)).card at hx
  have hu : ((primesUpTo (2*n)).filter (n < ·)).card ≤
      ((primesUpTo x).filter (n < ·)).card := by
    apply card_le_card
    intro p hp
    simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
    unfold n at *
    exact ⟨⟨⟨hp.1.1.1, by omega⟩, hp.1.2⟩, hp.2⟩
  have hs : ((primesUpTo x).filter (fun p => ¬ n < p)).card ≤ n.primeCounting := by
    rw [← primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    simp only [primesUpTo, mem_filter, mem_primesLE] at hp ⊢
    exact ⟨le_of_not_gt hp.2, hp.1.2⟩
  have := card_filter_add_card_filter_not (s := primesUpTo x) (n < ·)
  change (primesUpTo x).card ≤ 4 * ((primesUpTo x).filter (n < ·)).card
  omega
