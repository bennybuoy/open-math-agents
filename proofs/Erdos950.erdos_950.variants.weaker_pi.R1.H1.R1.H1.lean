import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R1_H1_R1
/-! An elementary Selberg sieve for prime counts in arbitrary intervals. -/

open Finset Nat ArithmeticFunction Real
open scoped Nat.Prime ArithmeticFunction.Moebius
open OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1
noncomputable section

private def Y (d : ℕ) : ℝ := (μ d : ℝ) / d
private def W (z a : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, if a ∣ d then (μ (d/a) : ℝ) * Y d else 0

private lemma invertW (z l : ℕ) (hl : l ∈ Icc 1 z) :
    (∑ a ∈ Icc 1 z with l ∣ a, W z a) = Y l := by
  unfold W
  rw [sum_comm, sum_eq_single_of_mem l hl]
  · rw [sum_eq_single_of_mem l (by simp [hl])]
    · simp [Nat.div_self (show 0 < l from (mem_Icc.mp hl).1)]
    · intro a ha hne
      exact if_neg fun h => hne (Nat.dvd_antisymm h (mem_filter.mp ha).2)
  intro d hd hne
  obtain ⟨hd1,hdz⟩ := mem_Icc.mp hd
  by_cases h : l ∣ d
  · rw [← sum_filter, ← sum_mul]
    have he : (∑ a ∈ ((Icc 1 z).filter (l ∣ ·)).filter (· ∣ d), (μ (d/a) : ℝ)) =
        ∑ b ∈ (d/l).divisors, (μ b : ℝ) := by
      have hp : d/l ≠ 0 := by
        intro he
        have := Nat.mul_div_cancel' h
        rw [he, mul_zero] at this
        omega
      refine sum_bij' (fun a _ => d/a) (fun b _ => d/b) ?_ ?_ ?_ ?_ (by intros; rfl)
      · intro a ha
        simp only [mem_filter] at ha
        refine mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_, hp⟩
        rw [mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd (Nat.div_dvd_of_dvd ha.2)).mp
          (by rw [Nat.div_div_self ha.2 (by omega)]; exact ha.1.2)
      · intro b hb
        have hb' := (mem_divisors.mp hb).1
        have bd := hb'.trans (Nat.div_dvd_of_dvd h)
        have db := Nat.div_dvd_of_dvd bd
        have dp : 0 < d/b := Nat.pos_of_dvd_of_pos db hd1
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨⟨dp,(Nat.le_of_dvd hd1 db).trans hdz⟩,
          (Nat.dvd_div_iff_mul_dvd bd).mpr (by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd h).mp hb')⟩, db⟩
      · exact fun a ha => Nat.div_div_self (mem_filter.mp ha).2 (by omega)
      · exact fun b hb => Nat.div_div_self
          ((mem_divisors.mp hb).1.trans (Nat.div_dvd_of_dvd h)) (by omega)
    have hn : d/l ≠ 1 := fun he => hne (by
      have := Nat.mul_div_cancel' h
      simpa [he] using this.symm)
    rw [he, ← Int.cast_sum, ← coe_zeta_mul_apply, coe_zeta_mul_moebius]
    simp [hn]
  · exact sum_eq_zero fun a ha => if_neg fun ad => h ((mem_filter.mp ha).2.trans ad)

private def G (z : ℕ) : ℝ := ∑ d ∈ Icc 1 z, (μ d : ℝ)^2 / d

private lemma W_one (z : ℕ) : W z 1 = G z := by
  simp [W, G, Y, sq, mul_div_assoc]

private lemma boundW (z a : ℕ) : |W z a| ≤ z := by
  unfold W
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 z, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hμ (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      split
      · rw [Y, abs_mul, abs_div, Nat.abs_cast]
        exact mul_le_one₀ (hμ _) (by positivity) (div_le_one_of_le₀
          ((hμ _).trans hd') (by positivity))
      · simp
    _ = _ := by simp


private lemma diagonal (z : ℕ) :
    (∑ a ∈ Icc 1 z, ∑ b ∈ Icc 1 z, W z a * W z b * (a.gcd b : ℝ)) ≤ G z := by
  have hg (a b : ℕ) (ha : a ∈ Icc 1 z) :
      (a.gcd b : ℝ) = ∑ l ∈ Icc 1 z, if l ∣ a ∧ l ∣ b then (Nat.totient l : ℝ) else 0 := by
    have hp := (mem_Icc.mp ha).1
    have hpos := Nat.gcd_pos_of_pos_left b hp
    have he : ((Icc 1 z).filter fun l => l ∣ a ∧ l ∣ b) = (a.gcd b).divisors := by
      ext l
      simp only [mem_filter, mem_Icc, mem_divisors, dvd_gcd_iff]
      exact ⟨fun h => ⟨h.2,hpos.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,
        (Nat.le_of_dvd hp h.1.1).trans (mem_Icc.mp ha).2⟩, h.1⟩⟩
    rw [← sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]
  calc
    _ = ∑ a ∈ Icc 1 z, ∑ b ∈ Icc 1 z, ∑ l ∈ Icc 1 z,
        if l ∣ a ∧ l ∣ b then W z a * W z b * (Nat.totient l : ℝ) else 0 := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      rw [hg a b ha, mul_sum]
      simp [mul_ite]
    _ = ∑ l ∈ Icc 1 z, (Y l)^2 * (Nat.totient l : ℝ) := by
      rw [sum_congr (s₁ := Icc 1 z) rfl (fun a _ => sum_comm
        (f := fun b l => if l ∣ a ∧ l ∣ b then W z a * W z b * (Nat.totient l : ℝ) else 0)), sum_comm]
      refine sum_congr rfl fun l hl => ?_
      rw [← invertW z l hl, sq]
      rw [sum_mul_sum]
      simp only [sum_mul, sum_filter, ite_mul, zero_mul, ite_sum_zero, ← ite_and]
    _ ≤ _ := by
      refine sum_le_sum fun l hl => ?_
      have hp : (0:ℝ) < l := by exact_mod_cast (show 0 < l from (mem_Icc.mp hl).1)
      have ht : (Nat.totient l : ℝ) ≤ l := by exact_mod_cast totient_le l
      unfold Y
      grw [ht]
      exact le_of_eq (by field_simp)


private lemma interval (x k : ℕ) (hk : k ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc (x-k) x, f n = (∑ n ∈ Icc 1 x, f n) - ∑ n ∈ Icc 1 (x-k), f n := by
  have he : Ioc (x-k) x = Icc 1 x \ Icc 1 (x-k) := by
    ext n
    simp only [mem_Ioc, mem_sdiff, mem_Icc]
    omega
  rw [he, sum_sdiff_eq_sub (Icc_subset_Icc le_rfl (Nat.sub_le _ _))]

private lemma counts (x k d : ℕ) (hk : k ≤ x) (hd : 0 < d) :
    |(∑ n ∈ Ioc (x-k) x, if d ∣ n then (1:ℝ) else 0) - k / (d:ℝ)| ≤ 1 := by
  have he (m : ℕ) : (∑ n ∈ Icc 1 m, if d ∣ n then (1:ℝ) else 0) = ↑(m/d) := by
    have hs : ((Icc 1 m).filter (d ∣ ·)) = ((range m.succ).filter fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_range]
      omega
    rw [← sum_filter, hs, sum_const, Nat.card_multiples', nsmul_eq_mul, mul_one]
  have h (m : ℕ) : (m:ℝ)/d ≤ ↑(m/d) + (1:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show m ≤ (m/d + 1)*d by
      rw [add_mul, one_mul, mul_comm (m/d)]
      have := Nat.mod_add_div m d
      have := Nat.mod_lt m hd
      omega)
  rw [interval x k hk, he, he, abs_le]
  have ht : ((x-k:ℕ):ℝ)/d = x/(d:ℝ) - k/(d:ℝ) := by rw [Nat.cast_sub hk, sub_div]
  constructor <;> linarith [h x, h (x-k), Nat.cast_div_le (α := ℝ) (m := x) (n := d),
    Nat.cast_div_le (α := ℝ) (m := x-k) (n := d)]


private def T (z a n : ℕ) : ℝ := if a ∣ n then W z a * a else 0

private lemma pairBound (x k z a b : ℕ) (hk : k ≤ x)
    (ha : a ∈ Icc 1 z) (hb : b ∈ Icc 1 z) :
    (∑ n ∈ Ioc (x-k) x, T z a n * T z b n) ≤
      k * (W z a * W z b * (a.gcd b : ℝ)) + (z:ℝ)^4 := by
  have ap : 0 < a := (mem_Icc.mp ha).1
  have bp : 0 < b := (mem_Icc.mp hb).1
  have lp := Nat.lcm_pos ap bp
  let c : ℝ := W z a * a * (W z b * b)
  let N := ∑ n ∈ Ioc (x-k) x, if a.lcm b ∣ n then (1:ℝ) else 0
  have he : (∑ n ∈ Ioc (x-k) x, T z a n * T z b n) = c * N := by
    unfold N c T
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : a ∣ n <;> by_cases j : b ∣ n <;> simp [Nat.lcm_dvd_iff,h,j]
  have hc : |c| ≤ (z:ℝ)^4 := by
    unfold c
    simp only [abs_mul, Nat.abs_cast]
    have az : (a:ℝ) ≤ z := by exact_mod_cast (mem_Icc.mp ha).2
    have bz : (b:ℝ) ≤ z := by exact_mod_cast (mem_Icc.mp hb).2
    grw [boundW, boundW, az, bz]
    exact le_of_eq (by ring)
  have hm : c * (k / (a.lcm b : ℝ)) = k * (W z a * W z b * (a.gcd b : ℝ)) := by
    have ht : (a.gcd b : ℝ) * (a.lcm b : ℝ) = (a:ℝ)*b := by exact_mod_cast Nat.gcd_mul_lcm a b
    unfold c
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination - (W z a * W z b * k) * ht
  rw [he, ← hm, ← sub_le_iff_le_add', ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul hc (counts x k _ hk lp) (abs_nonneg _) (by positivity)).trans
    (by simp)


private lemma sieve (x k z : ℕ) (hk : k ≤ x) (hz : 1 ≤ z) :
    ((π x : ℝ) - π (x-k)) * G z ^ 2 ≤
      k * G z + (z:ℝ)^6 + z * G z ^ 2 := by
  let S := Ioc (x-k) x
  let A := Icc 1 z
  have upper : (∑ n ∈ S, (∑ a ∈ A, T z a n)^2) ≤ k * G z + (z:ℝ)^6 := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ a ∈ A, ∑ b ∈ A, (k * (W z a * W z b * (a.gcd b : ℝ)) + (z:ℝ)^4) := by
        refine sum_le_sum fun a ha => ?_
        rw [sum_comm]
        exact sum_le_sum fun b hb => pairBound x k z a b hk ha hb
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, A, Nat.card_Icc,
          Nat.add_sub_cancel]
        grw [diagonal]
        exact le_of_eq (by ring)
  have low : (∑ n ∈ S, if n ≤ z then G z ^ 2 else 0) ≤ z * G z ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hs : (S.filter (· ≤ z)) ⊆ A := by
      intro n hn
      obtain ⟨hn,hz'⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1), hz'⟩
    have hc := card_le_card hs
    simp [A] at hc
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  refine le_trans ?_ (add_le_add upper low)
  rw [← sum_prime_ind, ← sum_prime_ind, ← interval x k hk, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  by_cases hn : n.Prime
  · rw [if_pos hn, one_mul]
    split
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [add_zero, sum_eq_single_of_mem 1 (show 1 ∈ A by simp [A,hz])]
      · simp [T,W_one]
      · intro a ha hne
        have := (mem_Icc.mp ha).2
        exact if_neg fun h => by rcases (Nat.dvd_prime hn).mp h with h|h <;> omega
  · rw [if_neg hn, zero_mul]
    split <;> positivity


private lemma log_bound (z : ℕ) : log (z+1 : ℝ) ≤ 2 * G z := by
  let A := Icc 1 z
  let f (a b : ℕ) := ((b:ℝ)^2)⁻¹ * ((μ a : ℝ)^2 / a)
  have hf (a b : ℕ) : 0 ≤ f a b := by unfold f; positivity
  have hh := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  push_cast at hh
  apply hh.trans
  calc
    _ ≤ ∑ n ∈ A, ∑ a ∈ A, ∑ b ∈ A, if b^2*a = n then f a b else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hnz⟩ := mem_Icc.mp hn
      obtain ⟨a,b,ha,hb,e,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
      have am : a ∈ A := mem_Icc.mpr ⟨ha,(Nat.le_of_dvd hn1
        (show a ∣ n by rw [← e]; simp)).trans hnz⟩
      have bm : b ∈ A := mem_Icc.mpr ⟨hb,(Nat.le_of_dvd hn1
        (show b ∣ n by rw [← e, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hnz⟩
      have hp (i j : ℕ) : 0 ≤ if j^2*i = n then f i j else 0 := by
        split <;> simp [hf]
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ j ∈ A, if j^2*i = n then f i j else 0)
        (fun i _ => sum_nonneg fun j _ => hp i j) am)
      refine le_trans ?_ (single_le_sum (fun j _ => hp a j) bm)
      have hm : (μ a : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
      unfold f
      rw [if_pos e, hm, ← e]
      push_cast
      exact le_of_eq (by field_simp)
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, f a b := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      simp only [sum_ite_eq]
      split <;> simp [hf]
    _ ≤ _ := by
      rw [sum_comm]
      unfold f
      simp only [← mul_sum, ← sum_mul]
      have hs : (∑ b ∈ A, ((b:ℝ)^2)⁻¹) ≤ 2 := by
        have he : A = Ioo 0 (z+1) := by ext; simp [A]; omega
        rw [he]
        simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (z+1))
      exact mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ => by positivity)


theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1_H1_R1.H1 := by
  have h2 : 0 < Real.log 2 := log_pos (by norm_num)
  refine ⟨36 / Real.log 2, by positivity, ?_⟩
  intro x k hk hkx
  have hex : ∃ n : ℕ, k < (n+1)^6 :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_self_pow (by decide) _)⟩
  let z := Nat.find hex
  have hu : k < (z+1)^6 := Nat.find_spec hex
  have hz : 1 ≤ z := by
    by_contra! h
    rw [show z = 0 by omega] at hu
    norm_num at hu
    omega
  have hl : z^6 ≤ k := by
    have hm : ¬ k < (z-1+1)^6 := Nat.find_min hex (show z-1 < z by omega)
    rwa [Nat.sub_add_cancel hz, not_lt] at hm
  have hg : 1 ≤ G z := by
    have hm : 1 ∈ Icc 1 z := by simp [hz]
    unfold G
    refine le_trans ?_ (single_le_sum (f := fun d : ℕ => (μ d : ℝ)^2 / d)
      (fun _ _ => by positivity) hm)
    simp
  have gp : 0 < G z := by linarith
  have gz : G z ≤ z := by
    rw [← W_one]
    exact (le_abs_self _).trans (boundW z 1)
  have hl' : (z:ℝ)^6 ≤ k := by exact_mod_cast hl
  have hzg : (z:ℝ) * G z ≤ k := by
    grw [gz, ← sq]
    exact le_trans (by exact_mod_cast (Nat.pow_le_pow_right hz (show 2 ≤ 6 by decide))) hl'
  have hs : ((π x : ℝ) - π (x-k)) * G z ≤ 3*k := by
    apply le_of_mul_le_mul_right _ gp
    have h₁ := mul_le_mul_of_nonneg_right hzg gp.le
    have h₂ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k)
    linarith [sieve x k z hkx hz]
  have hlog : log ((k:ℝ)+1) ≤ 12 * G z := by
    have ht : (k:ℝ)+1 ≤ ((z:ℝ)+1)^6 := by exact_mod_cast (show k+1 ≤ (z+1)^6 from hu)
    have hh := log_le_log (by positivity) ht
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [log_bound z]
  have hlog' := (log_le_log (show (0:ℝ) < k by positivity)
    (show (k:ℝ) ≤ k+1 by linarith)).trans hlog
  have hp := (Chebyshev.psi_ge k).trans (Chebyshev.psi_le_primeCounting_mul_log k)
  have hc := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) (π k))
  apply le_of_mul_le_mul_right _ gp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith [mul_le_mul_of_nonneg_right hs h2.le]

