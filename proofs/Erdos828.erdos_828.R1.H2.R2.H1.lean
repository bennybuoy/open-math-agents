import OMAReductions.R_Erdos828_erdos_828_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R1_H2_R2.H1 := by
  intro a m p hp hn hpos hle
  have h : 0 < (p : ℤ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hn), Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  let t : ℤ := Nat.totient m
  constructor
  · rintro ⟨k, hk⟩
    have he : (m : ℤ) + a = ((p : ℤ) - 1) * (t * k - m) := by
      change (p : ℤ) * m + a = ((p : ℤ) - 1) * t * k at hk
      linear_combination hk
    rw [he] at hpos hle
    have hlo := pos_of_mul_pos_right hpos h.le
    have hhi : t * k - m ≤ t := le_of_mul_le_mul_left hle h
    have hr : (m : ℤ) % t = m - (k - 1) * t := by
      have e : (m : ℤ) - (k - 1) * t = t - (t * k - m) := by ring
      calc
        _ = ((m : ℤ) - (k - 1) * t) % t := by rw [Int.sub_mul_emod_self_right]
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    change (m : ℤ) + a = ((p : ℤ) - 1) * (t - m % t)
    rw [he, hr]
    ring
  · intro he
    refine ⟨(m : ℤ) / t + 1, ?_⟩
    change (m : ℤ) + a = ((p : ℤ) - 1) * (t - m % t) at he
    change (p : ℤ) * m + a = ((p : ℤ) - 1) * t * (m / t + 1)
    rw [Int.emod_def] at he
    linear_combination he
