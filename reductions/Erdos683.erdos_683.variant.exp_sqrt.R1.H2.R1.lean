import OMAReductions.R_Erdos683_erdos_683_variant_exp_sqrt_R1

namespace OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1_H2_R1

private theorem block_dvd (n k m : ℕ) (hl : n - k < m) (hu : m ≤ n) :
    m ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : n - k < m
    · exact dvd_mul_of_dvd_right (ih h) _
    · have he : n - k = m := by omega
      rw [he]
      exact dvd_mul_right _ _

/-- Elementary exponential domination, allowing for rounding down twice. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((t + 1) * C) ^ 2 ≤ 2 ^ t

/-- A uniform quadratic bound in the bit length for gaps to the next prime. -/
def H2 : Prop :=
  ∃ A T : ℕ, ∀ t x : ℕ, T ≤ t → x < 2 ^ t →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + A * t ^ 2

/-- Above the cutoff, every block of B t² integers contains a number
with a prime factor at least the cutoff. -/
def H3 : Prop :=
  ∃ B T : ℕ, ∀ t x : ℕ, T ≤ t → 2 ^ t ≤ x →
    ∃ m p : ℕ, x < m ∧ m ≤ x + B * t ^ 2 ∧ p.Prime ∧ p ∣ m ∧ 2 ^ t ≤ p

theorem main : H1 → H2 → H3 → OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1.H2 := by
  rintro growth ⟨A, U, gaps⟩ ⟨B, V, blocks⟩
  let C := A + B + 1
  have hc : 1 ≤ C := by unfold C; omega
  obtain ⟨W, hw⟩ := growth C hc
  let T := U + V + W + 1
  refine ⟨C, (T * C) ^ 2, hc, ?_⟩
  intro n k hk hn
  let t := Nat.sqrt k / C
  have ht : T ≤ t := (Nat.le_div_iff_mul_le hc).mpr (Nat.le_sqrt'.mpr hk)
  have htpos : 0 < t := by unfold T at ht; omega
  have hsmall : k < 2 ^ t := by
    have hs : Nat.sqrt k < (t + 1) * C :=
      (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self t)
    exact (Nat.sqrt_lt'.mp hs).trans_le (hw t (by unfold T at ht; omega))
  have hsize : C ^ 2 * t ^ 2 ≤ k := by
    rw [← mul_pow, Nat.mul_comm C t]
    exact Nat.le_sqrt'.mp (Nat.div_mul_le_self _ _)
  have hlen (D : ℕ) (hd : D < C) : D * t ^ 2 < k := by
    have hd' : D < C ^ 2 := by nlinarith
    exact (Nat.mul_lt_mul_of_pos_right hd' (by positivity)).trans_le hsize
  let x := n - k + 1
  by_cases hx : x < 2 ^ t
  · obtain ⟨p, hp, hxp, hpu⟩ := gaps t x (by unfold T at ht; omega) hx
    have ha := hlen A (by unfold C; omega)
    have hpn : p ≤ n := by
      unfold x at hpu
      omega
    exact ⟨p, hp, hp.dvd_choose (by unfold x at hxp; omega)
      (by unfold x at hxp; omega) hpn, Or.inl hxp⟩
  · obtain ⟨m, p, hxm, hmu, hp, hd, hbig⟩ :=
      blocks t x (by unfold T at ht; omega) (le_of_not_gt hx)
    have hb := hlen B (by unfold C; omega)
    have hmn : m ≤ n := by
      unfold x at hmu
      omega
    have hv := hd.trans (block_dvd n k m (by unfold x at hxm; omega) hmn)
    rw [Nat.descFactorial_eq_factorial_mul_choose, hp.dvd_mul, hp.dvd_factorial] at hv
    exact ⟨p, hp, hv.resolve_left (by omega), Or.inr hbig⟩

end OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1_H2_R1
