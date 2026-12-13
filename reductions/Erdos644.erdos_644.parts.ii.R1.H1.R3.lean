import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1

namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R3

open Filter Erdos644

/-- Padding each edge with fresh private vertices should preserve the lower bound. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Monotone (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ))

/-- Amplification at exact multiples. The threshold for the multiplier may depend
on the starting uniformity, and the loss per copy may be any fixed fraction of it. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ᶠ m : ℕ in atTop, (m : ℝ) * (((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) - ε * k) ≤ ((Hypergraph.subfamilyTransversalBound (m * k) r 2).toNat : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_ii_R1.H1 := by
  intro mono amp r hr
  let F (r k : ℕ) : ℝ := (Hypergraph.subfamilyTransversalBound k r 2).toNat
  let u (k : ℕ) := F r k / k
  have hn (k : ℕ) : 0 ≤ u k := by unfold u F; positivity
  have hb : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨2, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    apply (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mpr
    unfold F
    exact_mod_cast ENat.toNat_le_of_le_natCast
      (erdos_644.variants.elementary_upper_bound k r hr)
  refine ⟨limsup u atTop, show Tendsto u atTop _ from tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    by_cases h : a < 0
    · exact Eventually.of_forall fun k => h.trans_le (hn k)
    obtain ⟨b, hab, hbL⟩ := exists_between ha
    obtain ⟨c, hbc, hcL⟩ := exists_between hbL
    have bp : 0 < b := lt_of_le_of_lt (le_of_not_gt h) hab
    have freq := frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_le atTop hn) hcL
    obtain ⟨k, hck, hk, hm⟩ := (freq.and_eventually
      ((eventually_gt_atTop 0).and (amp r hr (c - b) (sub_pos.mpr hbc)))).exists
    have hck' := (lt_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp hck
    obtain ⟨M, hM⟩ := eventually_atTop.1 hm
    obtain ⟨N, hN⟩ := exists_nat_gt (b * k / (b - a))
    filter_upwards [eventually_ge_atTop (M * k), eventually_ge_atTop N,
      eventually_gt_atTop 0] with n hmn hnn hn0
    have big := (div_lt_iff₀ (sub_pos.mpr hab)).mp
      (hN.trans_le (Nat.cast_le.mpr hnn))
    let m := n / k
    have hmM : M ≤ m := (Nat.le_div_iff_mul_le hk).mpr hmn
    have rem : (n : ℝ) < (m : ℝ) * k + k := by
      have ht : n < m * k + k := by
        have eq := Nat.mod_add_div n k
        rw [Nat.mul_comm k] at eq
        have := Nat.mod_lt n hk
        unfold m
        omega
      exact_mod_cast ht
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mpr
    calc
      a * n < (m : ℝ) * (b * k) := by
        linarith [mul_lt_mul_of_pos_left rem bp]
      _ ≤ (m : ℝ) * (F r k - (c - b) * k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ F r (m * k) := hM m hmM
      _ ≤ F r n := mono r hr (Nat.div_mul_le_self n k)
  · exact fun _ h => eventually_lt_of_limsup_lt h hb

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R3
