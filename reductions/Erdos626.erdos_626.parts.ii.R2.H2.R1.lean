import OMAReductions.R_Erdos626_erdos_626_parts_ii_R2

namespace OMA.R_Erdos626_erdos_626_parts_ii_R2_H2_R1

open Filter Erdos626
open scoped Topology

/-- Padding with isolated vertices, starting with the one-vertex graph. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 4 ≤ m → ∀ i j : ℕ, 1 ≤ i → i ≤ j →
    1 ≤ h m i ∧ h m i ≤ h m j

/-- Amplification on powers only. For any two positive thresholds a < b,
a sufficiently large graph order n beating exponent b allows exponent a
at orders n^k for all sufficiently large k (depending on n). -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 4 ≤ m → ∀ a b : ℝ, 0 < a → a < b →
    ∀ᶠ n : ℕ in atTop, b * Real.log n < Real.log (h m n : ℝ) →
      ∀ᶠ k : ℕ in atTop, a * k * Real.log n ≤ Real.log (h m (n ^ k) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_parts_ii_R2.H2 := by
  intro pad amp m hm
  by_cases small : m ≤ 2
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    rw [h_of_le_two m n small, div_self (Real.log_pos (by exact_mod_cast hn)).ne']
  have big : 4 ≤ m := by obtain ⟨r, hr⟩ := hm; omega
  let f := fun n : ℕ => Real.log (h m n : ℝ) / Real.log n
  have bounds : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hp : (1 : ℝ) ≤ h m n := by exact_mod_cast (pad m hm big n n hn.le le_rfl).1
    have hu : h m n ≤ n := by
      unfold h
      apply csSup_le'
      rintro c ⟨G, -, hc⟩
      have hg := G.chromaticNumber_le_card
      rw [hc, Fintype.card_fin] at hg
      exact_mod_cast hg
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    exact ⟨div_nonneg (Real.log_nonneg hp) hl.le,
      (div_le_iff₀ hl).2 (by rw [one_mul]; exact Real.log_le_log (by linarith) (by exact_mod_cast hu))⟩
  refine ⟨limsup f atTop, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro x hx
    by_cases neg : x < 0
    · exact bounds.mono fun _ h' => neg.trans_le h'.1
    have xpos := le_of_not_gt neg
    obtain ⟨a, xa, al⟩ := exists_between hx
    obtain ⟨b, ab, bl⟩ := exists_between al
    have lo : IsBoundedUnder (· ≥ ·) atTop f :=
      isBoundedUnder_of_eventually_ge (bounds.mono fun _ t => t.1)
    have freq := frequently_lt_of_lt_limsup lo.isCoboundedUnder_le bl
    obtain ⟨n, hn, hn1, step⟩ := (freq.and_eventually
      ((eventually_gt_atTop 1).and (amp m hm big a b (xpos.trans_lt xa) ab))).exists
    have ln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (step ((lt_div_iff₀ ln).1 hn))
    obtain ⟨J, hJ⟩ := exists_nat_gt (x / (a - x))
    filter_upwards [eventually_ge_atTop (n ^ (K + J)), eventually_gt_atTop 1] with N hN hN1
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hN1.le hn1
    have kl : K + J ≤ k := by
      by_contra! bad
      exact (not_le_of_gt hk') ((pow_le_pow_right₀ hn1.le bad).trans hN)
    have kj : x < (k : ℝ) * (a - x) :=
      (div_lt_iff₀ (sub_pos.mpr xa)).1 (hJ.trans_le (by exact_mod_cast (show J ≤ k by omega)))
    have lg := Real.log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ (n : ℝ) ^ (k+1) by exact_mod_cast hk'.le)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at lg
    obtain ⟨hp, hu⟩ := pad m hm big (n ^ k) N (one_le_pow₀ hn1.le) hk
    apply (lt_div_iff₀ (Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN1))).2
    calc
      x * Real.log N ≤ x * (((k : ℝ) + 1) * Real.log n) := mul_le_mul_of_nonneg_left lg xpos
      _ = x * ((k : ℝ) + 1) * Real.log n := (mul_assoc _ _ _).symm
      _ < a * k * Real.log n := mul_lt_mul_of_pos_right (by nlinarith) ln
      _ ≤ _ := (hK k (by omega)).trans (Real.log_le_log (by exact_mod_cast (show 0 < h m (n ^ k) from hp)) (by exact_mod_cast hu))
  · intro x hx
    exact eventually_lt_of_limsup_lt hx
      (isBoundedUnder_of_eventually_le (bounds.mono fun _ t => t.2))

end OMA.R_Erdos626_erdos_626_parts_ii_R2_H2_R1
