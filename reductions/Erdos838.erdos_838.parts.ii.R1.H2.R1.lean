import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1

open EuclideanGeometry Erdos838

namespace OMA.R_Erdos838_erdos_838_parts_ii_R1_H2_R1

/-- Arbitrarily large dyadic configurations, for instance on a parabola. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ ∃ P : Finset ℝ²,
    P.card = 2 ^ m ∧ NonTrilinear (P : Set ℝ²)

/-- Restriction to fewer points preserves general position and cannot increase the count. -/
def H2 : Prop :=
  ∀ (P : Finset ℝ²) (n : ℕ), NonTrilinear (P : Set ℝ²) → n ≤ P.card →
    ∃ Q : Finset ℝ², Q.card = n ∧ NonTrilinear (Q : Set ℝ²) ∧
      numConvexSubsets Q ≤ numConvexSubsets P

/-- Amplify one finite configuration to sufficiently high integer powers of its size.
The allowed excess in log base two is at most (m*t)^2/r. -/
def H3 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ m ≥ M, ∀ P : Finset ℝ²,
    P.card = 2 ^ m → NonTrilinear (P : Set ℝ²) →
    ∃ T : ℕ, ∀ t ≥ T, ∃ Q : Finset ℝ²,
      Q.card = 2 ^ (m * t) ∧ NonTrilinear (Q : Set ℝ²) ∧
      numConvexSubsets Q ^ r ≤ (numConvexSubsets P ^ r) ^ (t ^ 2) * 2 ^ ((m * t) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos838_erdos_838_parts_ii_R1.H2 := by
  classical
  have rounding (b m d : ℕ) (hm : m ≤ d) (hd : 3 * b * m ≤ d) :
      b * (d + m) ^ 2 ≤ (b + 1) * d ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (b * m) hm, Nat.mul_le_mul_right d hd]
  intro hex cut grow k hk
  let r := 3 * k
  obtain ⟨M, hg⟩ := grow r (by unfold r; omega)
  let good : ℕ → Prop := fun a => ∃ m ≥ M + 1, ∃ P : Finset ℝ²,
    P.card = 2 ^ m ∧ NonTrilinear (P : Set ℝ²) ∧ numConvexSubsets P ^ r ≤ 2 ^ (a * m ^ 2)
  have he : ∃ a, good a := by
    obtain ⟨m, hm, P, hp, hn⟩ := hex (M + 1)
    refine ⟨numConvexSubsets P ^ r, m, hm, P, hp, hn, ?_⟩
    have hm' : 0 < m := by omega
    exact (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by positivity)))
  let a := Nat.find he
  obtain ⟨m, hm, P, hp, hn, hc⟩ := show good a from Nat.find_spec he
  have hm' : 0 < m := by omega
  obtain ⟨T, ht⟩ := hg m (by omega) P hp hn
  let D := m + m * T + 3 * (a + 1) * m
  refine ⟨a - 1, r, max 4 (2 ^ D), by unfold r; omega, le_max_left _ _, ?_⟩
  intro n h
  let d := Nat.log 2 n
  have hd : D ≤ d := Nat.le_log_of_pow_le (by decide) ((le_max_right _ _).trans h)
  have hmd : m ≤ d := by unfold D at hd; omega
  constructor
  · intro S hs hS
    obtain ⟨Q, hq, hQ, hle⟩ := cut S (2 ^ d) hS (by
      rw [hs]; exact Nat.pow_log_le_self 2 (by omega))
    by_cases ha : a = 0
    · simp only [ha, Nat.zero_sub, zero_mul, pow_zero]
      have hpos : 0 < numConvexSubsets S := by
        unfold numConvexSubsets
        refine (Set.ncard_pos ?_).mpr ?_
        · exact S.powerset.finite_toSet.subset (fun R hR => Finset.mem_powerset.mpr hR.1)
        exact ⟨∅, Finset.empty_subset _, by simp [ConvexIndep]⟩
      exact pow_pos hpos r
    by_contra! hbad
    have hsmall : good (a - 1) :=
      ⟨d, by omega, Q, hq, hQ, (Nat.pow_le_pow_left hle r).trans hbad.le⟩
    have : a ≤ a - 1 := Nat.find_min' he hsmall
    omega
  · let t := d / m + 1
    have htlo : d < m * t := by
      unfold t
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div d m
      have := Nat.mod_lt d hm'
      omega
    have hthi : m * t ≤ d + m := by
      unfold t
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le d m) _
    have htT : T ≤ t := by
      apply le_trans (b := d / m) _ (Nat.le_succ _)
      apply (Nat.le_div_iff_mul_le hm').mpr
      rw [Nat.mul_comm]
      unfold D at hd
      omega
    obtain ⟨Q, hq, hQ, hcount⟩ := ht t htT
    obtain ⟨S, hs, hS, hle⟩ := cut Q n hQ (by
      rw [hq]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
        (Nat.pow_le_pow_right (by decide) htlo))
    refine ⟨S, hs, hS, ?_⟩
    have hb : numConvexSubsets S ^ r ≤ 2 ^ ((a + 1 + 1) * d ^ 2) := by
      calc
        _ ≤ numConvexSubsets Q ^ r := Nat.pow_le_pow_left hle _
        _ ≤ _ := hcount
        _ ≤ (2 ^ (a * m ^ 2)) ^ (t ^ 2) * 2 ^ ((m * t) ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
        _ = 2 ^ ((a + 1) * (m * t) ^ 2) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left (a + 1)
          (Nat.pow_le_pow_left hthi 2)).trans (rounding (a + 1) m d (by omega)
            (by unfold D at hd; omega)))
    rw [Nat.mul_comm k r, pow_mul]
    refine (Nat.pow_le_pow_left hb k).trans ?_
    rw [← pow_mul, Nat.mul_comm _ k, ← Nat.mul_assoc]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_right
    unfold r
    nlinarith [Nat.mul_le_mul_left k (show a ≤ a - 1 + 1 by omega)]

end OMA.R_Erdos838_erdos_838_parts_ii_R1_H2_R1
