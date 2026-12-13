import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R2.H2 := by
  intro T hT
  obtain ⟨a, ha, lo⟩ := T.exists_min_image Prod.fst hT
  obtain ⟨b, hb, hi⟩ := T.exists_max_image Prod.fst hT
  by_cases e : a.1 = b.1
  · obtain ⟨u, hu, low⟩ := T.exists_min_image Prod.snd hT
    obtain ⟨v, hv, high⟩ := T.exists_max_image Prod.snd hT
    refine ⟨u, hu, v, hv, u, hu, ?_⟩
    have h : T.card ≤ (Finset.Icc u.2 v.2).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · exact fun p hp => Finset.mem_Icc.mpr ⟨low p hp, high p hp⟩
      · intro p hp q hq he
        exact Prod.ext (le_antisymm ((hi p hp).trans (e ▸ lo q hq))
          ((hi q hq).trans (e ▸ lo p hp))) he
    rw [Int.card_Icc] at h
    have hh := le_max_right |v.1-u.1| |v.2-u.2|
    have := le_trans (le_abs_self _) hh
    dsimp only
    omega
  let w := b.1 - a.1
  have hw : 0 < w := sub_pos.mpr (lt_of_le_of_ne (lo b hb) e)
  let D := fun p : ℤ × ℤ => w * (p.2-a.2) - (b.2-a.2)*(p.1-a.1)
  obtain ⟨c, hc, bound⟩ := T.exists_max_image (fun p => |D p|) hT
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  let d := |D c|
  let k := 2*d / w
  have hd : 0 ≤ d := abs_nonneg _
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) hw.le
  have wk : w*k ≤ 2*d := by
    have h := Int.emod_add_mul_ediv (2*d) w
    have hn := Int.emod_nonneg (2*d) hw.ne'
    unfold k
    omega
  -- On each vertical line, successive determinants differ by w.
  let f := fun p => D p + d
  have h : T.card ≤ ((Finset.Icc a.1 b.1) ×ˢ (Finset.Icc 0 k)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, f p / w))
    · intro p hp
      have hdp : -d ≤ D p ∧ D p ≤ d := abs_le.mp (bound p hp)
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨lo p hp, hi p hp⟩,
        Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by dsimp [f]; omega) hw.le, ?_⟩⟩
      exact Int.ediv_le_ediv hw (by dsimp [f]; omega)
    · intro p hp q hq he
      obtain ⟨ex, eq⟩ := Prod.mk.inj he
      have diff : f p - f q = w * (p.2 - q.2) := by
        unfold f D
        rw [ex]
        ring
      have ep := Int.emod_add_mul_ediv (f p) w
      rw [eq] at ep
      have eq' := Int.emod_add_mul_ediv (f q) w
      have small : -w < w * (p.2-q.2) ∧ w * (p.2-q.2) < w := by
        have := Int.emod_lt_of_pos (f p) hw
        have := Int.emod_lt_of_pos (f q) hw
        have := Int.emod_nonneg (f p) hw.ne'
        have := Int.emod_nonneg (f q) hw.ne'
        omega
      refine Prod.ext ex ?_
      rcases lt_trichotomy p.2 q.2 with hl | hl | hl
      · have := mul_le_mul_of_nonneg_left (show p.2-q.2 ≤ -1 by omega) hw.le
        linarith
      · exact hl
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ p.2-q.2 by omega) hw.le
        linarith
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at h
  have h' : (T.card : ℤ) ≤ (w+1)*(k+1) := by
    zify at h
    rw [Int.toNat_of_nonneg (by unfold w at hw; omega), Int.toNat_of_nonneg (by omega)] at h
    unfold w
    linarith
  have size : (T.card : ℤ) ≤ 4*(1+w+d) := by nlinarith
  change T.card ≤ 4 * (1 + (max |w| |b.2-a.2|).natAbs + (D c).natAbs)
  have := le_max_left |w| |b.2-a.2|
  have := le_trans (le_abs_self _) (le_max_left |w| |b.2-a.2|)
  unfold d at size
  rw [← Int.natCast_natAbs (D c)] at size
  omega
