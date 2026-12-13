import OMAReductions.R_Erdos685_erdos_685_parts_ii_R1_H2_R1

/-! A finite sequence of geometric intervals suffices by Chebyshev's estimates. -/

open Filter Finset Real

private lemma upper : ∀ᶠ x : ℕ in atTop,
    (x.primeCounting : ℝ) * log x ≤ 4 * x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2] with x h hx
  rw [Nat.floor_natCast] at h
  have hpos : (1 : ℝ) < x := by exact_mod_cast hx
  exact ((le_div_iff₀ (log_pos hpos)).mp h).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)])
      (Nat.cast_nonneg x))

private noncomputable def total (x : ℕ) : ℝ :=
  ∑ p ∈ x.primesLE, (1 : ℝ) / p

private lemma block (k x : ℕ) (hk : 32 ≤ k) (hx : k ≤ x) (hxx : 32*x ≤ k^2)
    (hu : (x.primeCounting : ℝ) * log x ≤ 4 * x) :
    1 ≤ 32 * log k * (total (32*x) - total x) := by
  have hxr : (32 : ℝ) ≤ x := by exact_mod_cast hk.trans hx
  have xp : (0 : ℝ) < x := by linarith
  have kl := log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hlog : log (32 * (x : ℝ) + 1) ≤ 2 * x := by
    have h := log_le_log (by positivity : (0:ℝ) < 32*x+1)
      (show 32*(x:ℝ)+1 ≤ 33*x by linarith)
    rw [log_mul (by norm_num) xp.ne'] at h
    linarith [log_le_sub_one_of_pos xp, log_le_sub_one_of_pos (show (0:ℝ) < 33 by norm_num)]
  have hl := Chebyshev.pi_ge (32*x)
  rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (log_pos (by linarith : (1:ℝ) < 32*x))] at hl
  have ht := log_le_log (by positivity : (0:ℝ) < 32*x)
    (show 32*(x:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast hxx)
  rw [log_pow, Nat.cast_ofNat] at ht
  have hc : 5 * (x:ℝ) ≤ ((32*x).primeCounting : ℝ) * log k := by
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (32*x).primeCounting),
      mul_lt_mul_of_pos_left log_two_gt_d9 xp]
  have hu' := (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity : (0:ℝ) < k) (Nat.cast_le.mpr hx))
    (Nat.cast_nonneg x.primeCounting)).trans hu
  have sub := Nat.primesLE_mono (show x ≤ 32*x by omega)
  have hs : ((32*x).primeCounting : ℝ) - x.primeCounting ≤
      32 * x * (total (32*x) - total x) := by
    unfold total
    rw [← sum_sdiff sub, add_sub_cancel_right, ← Nat.primesLE_card_eq_primeCounting,
      ← Nat.primesLE_card_eq_primeCounting, ← Nat.cast_sub (card_le_card sub),
      ← card_sdiff_of_subset sub, mul_sum, ← nsmul_one (A := ℝ) (#((32*x).primesLE \ x.primesLE)), ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    rw [← mul_div_assoc, mul_one, one_le_div (by exact_mod_cast hp₂.pos : (0:ℝ) < p)]
    exact_mod_cast hp₁
  apply le_of_mul_le_mul_left _ xp
  linarith [mul_le_mul_of_nonneg_right hs kl.le]

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_ii_R1_H2_R1.H1 := by
  intro m a b hm ha hb
  let L := 160*b
  let C := 32^L
  obtain ⟨M,hM⟩ := eventually_atTop.1 upper
  let K := max 32 (max M C)
  have tend : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [tend.eventually (eventually_ge_atTop (K : ℝ)),
    eventually_gt_atTop (C^a)] with n hn hn'
  intro k hlog hpow
  change (K : ℝ) ≤ log n at hn
  have hK : 32 ≤ K := le_max_left _ _
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hkk : K ≤ k := by
    have h := pow_le_pow_right₀ (h1.trans hn) hm
    rw [pow_one] at h
    exact Nat.cast_le.mp (hn.trans (h.trans hlog))
  have hk := hK.trans hkk
  have hM' : M ≤ k := le_trans (le_trans (le_max_left M C) (le_max_right 32 _)) hkk
  have hC : C ≤ k := le_trans (le_trans (le_max_right M C) (le_max_right 32 _)) hkk
  have hend : C*k < n := by
    by_contra! h
    have he := Nat.pow_le_pow_left h a
    rw [mul_pow] at he
    have hn0 : 0 < n := by omega
    have hh := he.trans (Nat.mul_le_mul_left (C^a) hpow)
    have eq : n^a = n * n^(a-1) := by
      conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ a by omega), pow_succ']
    rw [eq] at hh
    exact hn'.not_ge (Nat.le_of_mul_le_mul_right hh (by positivity))
  have accum (i : ℕ) (hi : i ≤ L) :
      (i : ℝ) ≤ 32 * log k * (total (32^i*k) - total k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hx : k ≤ 32^i*k := Nat.le_mul_of_pos_left _ (by positivity)
      have hy : 32*(32^i*k) ≤ k^2 := by
        rw [← mul_assoc, ← pow_succ', sq]
        exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 32) hi).trans hC)
      have hh := block k _ hk hx hy (hM _ (hM'.trans hx))
      rw [Nat.cast_succ, pow_succ', mul_assoc (32 : ℕ)]
      linarith [ih (by omega)]
  have hs : total (C*k) - total k ≤ Erdos685.primeRecipSum k n := by
    have hx : k ≤ C*k := Nat.le_mul_of_pos_left _ (by unfold C; positivity)
    unfold total Erdos685.primeRecipSum
    rw [← sum_sdiff (Nat.primesLE_mono hx), add_sub_cancel_right]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
      obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lt_of_not_ge fun h =>
        hout (Nat.mem_primesLE.mpr ⟨h,hpr⟩), hp.trans_lt hend⟩,hpr⟩
    · intros; positivity
  have kl := log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hh := (accum L le_rfl).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold L at hh
  rw [Nat.cast_mul, Nat.cast_ofNat] at hh
  have e : (Icc 1 k).filter Nat.Prime = k.primesLE := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [e, Nat.primesLE_card_eq_primeCounting, one_div, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity : (0:ℝ) < b)]
  apply le_of_mul_le_mul_right _ kl
  have hu := hM k hM'
  have hl := log_le_sub_one_of_pos (by positivity : (0:ℝ) < k)
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k), Nat.cast_nonneg (α := ℝ) b]
