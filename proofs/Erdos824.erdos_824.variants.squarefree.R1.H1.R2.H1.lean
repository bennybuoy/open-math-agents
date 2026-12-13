import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R2

/-! Count products of fixed-size subsets of primes in a power interval. -/

open Finset Filter Real

private lemma logBound {r C : ℝ} (hr : 0 < r) (hc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, C * log y ≤ y ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (inv_pos.mpr hc),
    eventually_gt_atTop (1 : ℝ)] with y h hy
  have hp : 0 < y := by linarith
  simp only [Real.norm_eq_abs, abs_of_pos (log_pos hy),
    abs_of_pos (rpow_pos_of_pos hp r)] at h
  exact (le_inv_mul_iff₀ hc).mp h

private lemma manyPrimes {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a ≤ 1) :
    ∀ᶠ y : ℝ in atTop, 4 * y ^ b ≤ (⌊y ^ a⌋₊.primeCounting : ℝ) := by
  filter_upwards [logBound (sub_pos.mpr hba) (by norm_num : (0:ℝ) < 24),
    (tendsto_rpow_atTop (hb.trans hba)).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (1:ℝ)] with y h hx hy
  have hp : 0 < y := by linarith
  change 2 ≤ y ^ a at hx
  have hx1 : 1 < y ^ a := by linarith
  have hl : log (y ^ a + 2) ≤ 2 * log (y ^ a) := by
    rw [two_mul, ← log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hl' : log (y ^ a) ≤ log y :=
    Real.log_le_log (by positivity) ((rpow_le_rpow_of_exponent_le hy.le ha).trans_eq (rpow_one y))
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ y ^ b by positivity)
  rw [← Real.rpow_add hp, sub_add_cancel] at ht
  have hu := mul_le_mul_of_nonneg_right hl' (show 0 ≤ y ^ b by positivity)
  have hv := le_mul_of_one_le_right (log_pos hx1).le (one_le_rpow hy.le hb.le)
  have hw := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr hx1.le)
  apply le_trans _ (Chebyshev.pi_ge' hx1)
  rw [le_div_iff₀ (log_pos hx1)]
  linarith

private lemma pool {a b : ℝ} (k : ℕ) (hb : 0 < b) (hba : b < a) (ha : a ≤ 1) :
    ∀ᶠ y : ℝ in atTop, ∃ P : Finset ℕ,
      y ^ b ≤ ((P.card + 1 - k : ℕ) : ℝ) ∧
      ∀ p ∈ P, Nat.Prime p ∧ y ^ b ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ^ a := by
  filter_upwards [manyPrimes hb hba ha,
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop ((k:ℝ)+1)),
    eventually_gt_atTop (0:ℝ)] with y h hk hy
  let S := Nat.primesLE ⌊y ^ a⌋₊
  let T := Iic ⌊y ^ b⌋₊
  refine ⟨S \ T, ?_, ?_⟩
  · have hs : S ⊆ (S \ T) ∪ T := by grind
    have hc := (card_le_card hs).trans (card_union_le _ _)
    simp only [S, Nat.primesLE_card_eq_primeCounting, T, Nat.card_Iic] at hc
    have hd : (S \ T).card + 1 ≤ (S \ T).card + 1 - k + k := by omega
    change (k:ℝ)+1 ≤ y ^ b at hk
    have hc' : (⌊y ^ a⌋₊.primeCounting : ℝ) ≤ ((S \ T).card : ℝ) + (⌊y ^ b⌋₊ : ℝ) + 1 := by
      rw [add_assoc]
      exact_mod_cast hc
    have hd' := Nat.cast_le (α := ℝ) |>.mpr hd
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add] at hd'
    linarith [Nat.floor_le (show 0 ≤ y ^ b by positivity)]
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hu,hp'⟩ := Nat.mem_primesLE.mp hs
    exact ⟨hp', (Nat.lt_of_floor_lt (lt_of_not_ge (mt mem_Iic.mpr ht))).le,
      (Nat.le_floor_iff (by positivity)).mp hu⟩

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R2.H1 := by
  intro δ hd hd' ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  let k := n + 1
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  let a : ℝ := 1 / k
  have had : a < δ := by simpa [a,k] using hn
  let t := min δ (ε / 2)
  have ht : 0 < t := lt_min hd (by positivity)
  have htd : t ≤ δ := min_le_left _ _
  have hte : t ≤ ε / 2 := min_le_right _ _
  let b : ℝ := (1 - t) / k
  have hb : 0 < b := div_pos (by linarith) hk
  have hba : b < a := div_lt_div_of_pos_right (by linarith) hk
  rw [← eventually_atTop]
  filter_upwards [pool k hb hba (by linarith),
    logBound (show 0 < ε - t by linarith) (show 0 < 2 * (k.factorial : ℝ) by positivity),
    eventually_gt_atTop (1:ℝ)] with y hP hl hy
  obtain ⟨P,hc,hp⟩ := hP
  have hy0 : 0 < y := by linarith
  have low : (y ^ b) ^ k = y ^ (1 - t) := by
    rw [← Real.rpow_mul_natCast hy0.le, show b * k = 1 - t from div_mul_cancel₀ _ hk.ne']
  have high : (y ^ a) ^ k = y := by
    rw [← Real.rpow_mul_natCast hy0.le, show a * k = 1 from div_mul_cancel₀ _ hk.ne', rpow_one]
  let M := (Icc 1 ⌊y⌋₊).filter fun d : ℕ =>
    y ≤ (d : ℝ) * y ^ δ ∧ ∀ q ∈ d.primeFactors, (q : ℝ) ≤ y ^ δ
  have factors (s : Finset ℕ) (hs : s ∈ P.powersetCard k) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun p h => (hp p ((mem_powersetCard.mp hs).1 h)).1
  have count : (P.powersetCard k).card ≤ M.card := by
    apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
    · intro s hs
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
      have lo : y ^ (1 - t) ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by
        rw [← low, ← sz, ← prod_const, Nat.cast_prod]
        exact prod_le_prod (fun _ _ => by positivity) fun p h => (hp p (sub h)).2.1
      have hi : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ y := by
        rw [Nat.cast_prod]
        apply le_trans _ high.le
        rw [← sz, ← prod_const]
        exact prod_le_prod (fun _ _ => by positivity) fun p h => (hp p (sub h)).2.2
      have pos : 0 < ∏ p ∈ s, p := prod_pos fun p h => (hp p (sub h)).1.pos
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos, (Nat.le_floor_iff hy0.le).mpr hi⟩, ?_, ?_⟩
      · apply le_trans _ (mul_le_mul_of_nonneg_right lo (show 0 ≤ y ^ δ by positivity))
        rw [← Real.rpow_add hy0]
        exact (rpow_one y).symm.le.trans (rpow_le_rpow_of_exponent_le hy.le (by linarith))
      · intro q hq
        change q ∈ (∏ p ∈ s, p).primeFactors at hq
        rw [factors s hs] at hq
        exact (hp q (sub hq)).2.2.trans (rpow_le_rpow_of_exponent_le hy.le had.le)
    · intro s hs u hu h
      exact (factors s hs).symm.trans ((congrArg Nat.primeFactors h).trans (factors u hu))
  rw [card_powersetCard] at count
  calc
    _ ≤ (y ^ b) ^ k / (k.factorial : ℝ) := by
      rw [low, le_div_iff₀ (by positivity)]
      calc
        _ = (2 * (k.factorial : ℝ) * log y) * y ^ (1 - ε) := by ring
        _ ≤ y ^ (ε - t) * y ^ (1 - ε) := mul_le_mul_of_nonneg_right hl (by positivity)
        _ = _ := by rw [← Real.rpow_add hy0, show ε - t + (1 - ε) = 1 - t by ring]
    _ ≤ (P.card.choose k : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc k)
        (by positivity)).trans (Nat.pow_le_choose k P.card)
    _ ≤ (M.card : ℝ) := Nat.cast_le.mpr count
    _ = ∑ _d ∈ M, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hdM
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hdM).1
      have h0 : 0 < d := h1
      exact (one_le_div (by positivity : 0 < (d : ℝ))).mpr ((Nat.le_floor_iff hy0.le).mp h2)
