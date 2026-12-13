import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1

namespace OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1

open Real

/-- A single Fermat quotient estimate per prime. The logarithm of the scale
replaces log p, so the deep estimate needs a small saving in the constant. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → C < p →
    let s := (p : ℝ) * exp (-log p / (51.9 * log (log p)))
    (padicValNat p (2 ^ (p - 1) - 1) : ℝ) <
      s * log 2 * log s

/-- Elementary real comparison. Below twice the scale use the size bound.
Above it, log n - log s is at least log 2, and the coefficient
of log n in the lifting error is only 1 / log p. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ p n : ℝ, C < p → 2 ≤ n →
    let s := p * exp (-log p / (51.9 * log (log p)))
    min (n * log 2 / log p)
      (s * log 2 * log s + log n / log p) <
      s * log 2 * log n

lemma size_bound {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (padicValNat p m : ℝ) ≤ log m / log p := by
  have h : (p : ℝ) ^ padicValNat p m ≤ m := by
    exact_mod_cast Nat.le_of_dvd hm (pow_padicValNat_dvd (p := p) (n := m))
  have hl := log_le_log (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _) h
  rw [log_pow] at hl
  exact (le_div_iff₀ (log_pos (by exact_mod_cast hp.one_lt))).mpr hl

/-- Compare both exponents inside the common multiple n*(p-1). -/
lemma lift_bound {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 1 < n) :
    padicValNat p (2 ^ n - 1) ≤
      padicValNat p (2 ^ (p - 1) - 1) + padicValNat p n := by
  letI : Fact p.Prime := ⟨hp⟩
  have hnd : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hd : p ∣ 2 ^ (p - 1) - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp
      (hp.coprime_iff_not_dvd.mpr hnd).symm)
  have ht : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) (by omega)
  have he := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) ht hd
    (fun h => hnd (hp.dvd_of_dvd_pow h)) (n := n) (by omega)
  rw [one_pow, ← pow_mul] at he
  rw [← he, ← padicValNat_dvd_iff_le (by
    have : 1 < (2 : ℕ) ^ ((p - 1) * n) :=
      one_lt_pow₀ (by decide) (Nat.mul_ne_zero (by omega) (by omega))
    omega)]
  apply dvd_trans (pow_padicValNat_dvd (p := p) (n := 2 ^ n - 1))
  rw [Nat.mul_comm, pow_mul]
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))).mpr
    (dvd_refl (2 ^ n - 1))
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow (p - 1) (2 ^ n) (by positivity))).mp
  simpa only [one_pow] using h.pow (p - 1)

theorem main : H1 → H2 → OMA.R_Erdos977_erdos_977_variants_stewart_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max 2 (max A B), ?_⟩
  intro p hp hpc n hn
  have ht : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) (by omega)
  apply lt_of_le_of_lt _ (hb p n (by exact_mod_cast (show B < p by omega))
    (by exact_mod_cast (show 2 ≤ n by omega)))
  apply le_min
  · refine (size_bound hp (show 0 < 2 ^ n - 1 by omega)).trans ?_
    apply div_le_div_of_nonneg_right _ (log_pos (by exact_mod_cast hp.one_lt)).le
    rw [← log_pow]
    apply log_le_log
    · exact_mod_cast (show 0 < 2 ^ n - 1 by omega)
    · exact_mod_cast Nat.sub_le (2 ^ n) 1
  · have h := lift_bound hp (by omega) hn
    exact le_trans (by exact_mod_cast h : (padicValNat p (2 ^ n - 1) : ℝ) ≤
      (padicValNat p (2 ^ (p - 1) - 1) : ℝ) + padicValNat p n)
      (add_le_add (ha p hp (by omega)).le (size_bound hp (by omega)))

end OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1
