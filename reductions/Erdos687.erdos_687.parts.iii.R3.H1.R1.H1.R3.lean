import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1

namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R3

open Filter Chebyshev

/-- Lower bound for the von Mangoldt mass, including all prime powers. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, let h := (n : ℝ) ^ (5 / 8 : ℝ); 
    h / 2 ≤ psi (n + h) - psi n

/-- Elementary growth estimate for the error from higher prime powers. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, let h := (n : ℝ) ^ (5 / 8 : ℝ); 
    2 * Real.sqrt (n + h) * Real.log (n + h) < h / 2

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 := by
  intro hm he
  refine ⟨1, ?_⟩
  filter_upwards [hm, he, eventually_ge_atTop 1] with n hn herr hn1
  let h := (n : ℝ) ^ (5 / 8 : ℝ); 
  have hh : 0 ≤ h := by unfold h; positivity
  have hx : 1 ≤ (n : ℝ) + h := le_add_of_le_of_nonneg (by exact_mod_cast hn1) hh
  have ht : theta n < theta (n + h) := by
    change h / 2 ≤ psi (n + h) - psi n at hn
    change 2 * Real.sqrt (n + h) * Real.log (n + h) < h / 2 at herr
    linarith [theta_le_psi n, psi_sub_theta_le hx]
  have hex : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ n + h := by
    by_contra! hnone
    have eq : Nat.primesLE ⌊(n : ℝ) + h⌋₊ = Nat.primesLE n := by
      ext p
      rw [Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff (by positivity)]
      constructor
      · rintro ⟨hp, hpr⟩
        exact ⟨le_of_not_gt fun hnp => (hnone p hpr hnp).not_ge hp, hpr⟩
      · rintro ⟨hp, hpr⟩
        exact ⟨le_add_of_le_of_nonneg (by exact_mod_cast hp) hh, hpr⟩
    rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE, eq] at ht
    exact lt_irrefl _ ht
  obtain ⟨p, hp, hnp, hle⟩ := hex
  refine ⟨p, hp, hnp, ?_⟩
  rw [one_pow, one_mul]
  have hd : ((p - n : ℕ) : ℝ) ≤ h := by
    rw [Nat.cast_sub hnp.le]
    linarith
  have heq : h ^ 8 = (n : ℝ) ^ 5 := by
    unfold h
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hb := (pow_le_pow_left₀ (by positivity) hd 8).trans_eq heq
  exact_mod_cast hb

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R3
