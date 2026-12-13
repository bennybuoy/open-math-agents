import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2

open Filter
open scoped Topology

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R2

-- Finite sieve estimate. All offsets outside T up to W are screened out.
-- The weighted count of primes, less within-block pairs, beats the total weight.
def H1 : Prop := ∀ (n : ℕ) (a : Fin 9 → ℕ), StrictMono a →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (X W : ℕ) (T B : Finset ℕ) (c : ℕ → Fin 9) (w : ℕ → ℝ),
      N ≤ X ∧ W ≤ X ∧ Monotone c ∧
      (∀ h ∈ T, h ≤ W ∧
        |(h : ℝ) / Real.log X - (a (c h) : ℝ) / (n + 1 : ℝ)| ≤ ε) ∧
      (∀ b ∈ B, X < b ∧ b ≤ 2 * X ∧ 0 ≤ w b ∧
        ∀ h : ℕ, h ≤ W → (b + h).Prime → h ∈ T) ∧
      let hits (b : ℕ) (i : Fin 9) := (T.filter fun h => c h = i ∧ (b + h).Prime).card
      let score (m : ℕ) : ℝ := (m : ℝ) - m * ((m : ℝ) - 1) / 2
      (∑ b ∈ B, w b) < ∑ b ∈ B, w b * ∑ i : Fin 9, score (hits b i)

-- For primes between X and 3X the log of the index is asymptotic to log X.
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ r : ℕ,
    X < Nat.nth Nat.Prime r → Nat.nth Nat.Prime r ≤ 3 * X →
      |Real.log r / Real.log X - 1| ≤ ε

open Real in
theorem index_estimate : H2 := by
  intro ε hε
  have hx : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hx
  have hsmall := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/8 by norm_num)
  have htiny := Real.isLittleO_log_id_atTop.bound (half_pos hε)
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_atTop_add_const_right _ 1 hx).eventually hsmall, hl.eventually htiny,
    hl.eventually (eventually_ge_atTop (log 4 / (ε / 2)))] with X hX hsmall htiny hbig
  intro r hlow hhigh
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by positivity
  have hl0 := log_pos hx1
  change ‖log ((X : ℝ) + 1)‖ ≤ 1 / 8 * ‖(X : ℝ) + 1‖ at hsmall
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ X + 1)] at hsmall
  have hcorr : log ((X : ℝ) + 1) ≤ 1 / 8 * (X + 1) := (le_norm_self _).trans hsmall
  have hpi : Nat.primeCounting X ≤ r := by
    rw [← Nat.primeCounting'_nth_eq r]
    exact Nat.monotone_primeCounting' hlow
  have hbase := (div_le_iff₀ hl0).mp ((Chebyshev.pi_ge X).trans
    (show (Nat.primeCounting X : ℝ) ≤ r by exact_mod_cast hpi))
  have hprod : (X : ℝ) ≤ 4 * r * log X := by
    nlinarith [Real.log_two_gt_d9]
  have hr0 : (0 : ℝ) < r := by
    by_contra! h
    exact hx0.not_ge (hprod.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hl0.le))
  have hlo := log_le_log hx0 hprod
  rw [log_mul (by positivity) hl0.ne', log_mul (by norm_num) hr0.ne'] at hlo
  have hrle : (r : ℝ) ≤ 3 * X := by
    have := Nat.add_two_le_nth_prime r
    exact_mod_cast (show r ≤ 3 * X by omega)
  have hhi := log_le_log hr0 hrle
  rw [log_mul (by norm_num) hx0.ne'] at hhi
  change ‖log (log X)‖ ≤ ε / 2 * ‖log X‖ at htiny
  rw [Real.norm_of_nonneg hl0.le] at htiny
  have hll := (le_norm_self _).trans htiny
  change log 4 / (ε / 2) ≤ log X at hbig
  have h4 := (div_le_iff₀ (half_pos hε)).mp hbig
  have h3 : log 3 ≤ log 4 := log_le_log (by norm_num) (by norm_num)
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hl0, div_le_iff₀ hl0]
  constructor <;> linarith [mul_pos hε hl0]

private lemma score_le (m : ℕ) :
    (m : ℝ) - m * ((m : ℝ) - 1) / 2 ≤ if 0 < m then 1 else 0 := by
  rcases m with _ | m
  · simp
  rw [if_pos (Nat.succ_pos _)]
  rcases m with _ | m
  · norm_num
  have h : (2 : ℝ) ≤ ↑(m + 1 + 1 : ℕ) := by exact_mod_cast (show 2 ≤ m + 1 + 1 by omega)
  nlinarith

private lemma two_hits (m : Fin 9 → ℕ)
    (hs : 1 < ∑ i : Fin 9, ((m i : ℝ) - m i * ((m i : ℝ) - 1) / 2)) :
    ∃ i j : Fin 9, i < j ∧ 0 < m i ∧ 0 < m j := by
  have hcard : 1 < (Finset.univ.filter fun i => 0 < m i).card := by
    have h := hs.trans_le (Finset.sum_le_sum (fun i _ => score_le (m i)))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  rcases hij.lt_or_gt with hlt | hgt
  · exact ⟨i, j, hlt, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  · exact ⟨j, i, hgt, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi).2⟩

private lemma adjacent_rise (s t : ℕ) (c : ℕ → Fin 9) (hst : s < t) (h : c s < c t) :
    ∃ r : ℕ, s ≤ r ∧ r < t ∧ c r < c (r + 1) := by
  by_contra! bad
  have down (m : ℕ) (hm : s ≤ m) (ht : m ≤ t) : c m ≤ c s := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (bad m hm ht).trans (ih (by omega))
  exact h.not_ge (down t hst.le le_rfl)

/-- Transfer the sieve estimate to a run of primes, keeping all intermediate
primes in the windows and controlling the logarithm of each index. -/
private lemma prime_windows (sieve : H1) (scale : H2) (n : ℕ) (a : Fin 9 → ℕ)
    (ha : StrictMono a) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (s t : ℕ) (b L : ℝ) (c : ℕ → Fin 9),
      N ≤ s ∧ s < t ∧ 0 < L ∧ c s < c t ∧
      ∀ r : ℕ, s ≤ r → r ≤ t →
        |((Nat.nth Nat.Prime r : ℝ) - b) / L - (a (c r) : ℝ) / (n + 1 : ℝ)| ≤ ε ∧
        |Real.log r / L - 1| ≤ ε := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((scale ε hε).and
    ((eventually_gt_atTop 1).and (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop N))))
  obtain ⟨X, W, T, B, c, w, hX, hW, hc, hT, hB, hw⟩ := sieve n a ha ε hε M
  obtain ⟨hlog, hX1, hcount⟩ := hM X hX
  obtain ⟨b, hb, hscore⟩ := Finset.exists_lt_of_sum_lt hw
  obtain ⟨hb1, hb2, hw0, cover⟩ := hB b hb
  let m (i : Fin 9) := (T.filter fun h => c h = i ∧ (b + h).Prime).card
  have hpos : 1 < ∑ i : Fin 9, ((m i : ℝ) - m i * ((m i : ℝ) - 1) / 2) := by
    by_contra! h
    exact hscore.not_ge (mul_le_of_le_one_right hw0 h)
  obtain ⟨i, j, hlt, hi, hj⟩ := two_hits m hpos
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hi
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hj
  obtain ⟨_, rfl, hp⟩ := Finset.mem_filter.mp hh
  obtain ⟨hkT, rfl, kp⟩ := Finset.mem_filter.mp hk
  have hhk : h < k := lt_of_not_ge fun hge => hlt.not_ge (hc hge)
  let s := Nat.primeCounting' (b + h)
  let t := Nat.primeCounting' (b + k)
  have hs : Nat.nth Nat.Prime s = b + h := Nat.nth_count hp
  have ht : Nat.nth Nat.Prime t = b + k := Nat.nth_count kp
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hst : s < t := mono.lt_iff_lt.mp (by rw [hs, ht]; omega)
  have hNs : N ≤ s := hcount.trans (Nat.monotone_primeCounting'
    (show X + 1 ≤ b + h by omega))
  refine ⟨s, t, b, Real.log X, fun r => c (Nat.nth Nat.Prime r - b), hNs, hst,
    Real.log_pos (by exact_mod_cast hX1), ?_, ?_⟩
  · simpa only [hs, ht, Nat.add_sub_cancel_left] using! hlt
  intro r hsr hrt
  have hlo := mono.monotone hsr
  have hhi := mono.monotone hrt
  rw [hs] at hlo
  rw [ht] at hhi
  have hkw := (hT k hkT).1
  have hbr : b ≤ Nat.nth Nat.Prime r := (Nat.le_add_right b h).trans hlo
  have heq := Nat.add_sub_of_le hbr
  have hbound : Nat.nth Nat.Prime r - b ≤ W :=
    (Nat.sub_le_iff_le_add'.mpr hhi).trans hkw
  have hm := cover _ hbound (by rw [heq]; exact Nat.prime_nth_prime r)
  have e := (hT _ hm).2
  rw [Nat.cast_sub hbr] at e
  exact ⟨e, hlog r (hb1.trans_le hbr) (hhi.trans (show b + k ≤ 3 * X by omega))⟩

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2.H1 := by
  intro sieve scale n a ha
  let x (i : Fin 9) := (a i : ℝ) / (n + 1 : ℝ)
  let e (k : ℕ) := 1 / ((k : ℝ) + 1)
  let P := {p : Fin 9 × Fin 9 // p.1 < p.2}
  have blocks (k : ℕ) : ∃ (p : P) (r : ℕ) (L : ℝ), k ≤ r ∧ 0 < L ∧
      |(primeGap r : ℝ) / L - (x p.val.2 - x p.val.1)| ≤ 2 * e k ∧
      |Real.log r / L - 1| ≤ e k := by
    obtain ⟨s,t,b,L,c,hs,hst,hL,hc,hw⟩ := prime_windows sieve scale n a ha (e k) (by unfold e; positivity) k
    obtain ⟨r,hr,hrt,hrc⟩ := adjacent_rise s t c hst hc
    obtain ⟨u,v⟩ := hw r hr hrt.le
    have w := (hw (r+1) (by omega) hrt).1
    refine ⟨⟨(c r,c (r+1)),hrc⟩, r,L,hs.trans hr,hL,?_,v⟩
    have le : Nat.nth Nat.Prime r ≤ Nat.nth Nat.Prime (r+1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self r)).le
    change |(primeGap r : ℝ) / L - (x (c (r+1)) - x (c r))| ≤ 2 * e k
    rw [primeGap, Nat.cast_sub le, sub_div]
    rw [abs_le, sub_div] at u w
    unfold x
    rw [abs_le]
    constructor <;> linarith
  choose p r L hr hL hu hv using blocks
  have freq : ∃ᶠ k in atTop, ∃ q : P, p k = q :=
    Frequently.of_forall fun k => ⟨p k,rfl⟩
  obtain ⟨q,hq⟩ := frequently_exists.mp freq
  refine ⟨q.val.1,q.val.2,q.property,?_⟩
  let d (z : P) := x z.val.2 - x z.val.1
  let u (k : ℕ) := (primeGap (r k) : ℝ) / L k - d (p k)
  let v (k : ℕ) := Real.log (r k) / L k
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hbound : Tendsto (fun k => 2 * e k) atTop (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul 2
    exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hu k) hbound
  have hv1 : Tendsto v atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hv k) he
  have lim : Tendsto (fun k => (u k + d q) / v k) atTop (𝓝 (d q)) := by
    have h := (hu0.add_const (d q)).div hv1 one_ne_zero
    rw [zero_add, div_one] at h
    exact h
  change MapClusterPt (d q) atTop Erdos5.normalizedGap
  rw [mapClusterPt_iff_frequently]
  intro S hS
  intro avoid
  have tr : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hnear : ∀ᶠ k in atTop, (u k + d q) / v k ∈ S := lim hS
  obtain ⟨k,hk,hin,hout⟩ := (hq.and_eventually (hnear.and (tr.eventually avoid))).exists
  apply hout
  change (u k + d q) / v k ∈ S at hin
  unfold u v at hin
  rw [hk, sub_add_cancel, div_div_div_cancel_right₀ (hL k).ne'] at hin
  exact hin

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R2
