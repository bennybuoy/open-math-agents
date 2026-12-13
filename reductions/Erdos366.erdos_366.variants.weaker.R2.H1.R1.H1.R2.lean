import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1

/-! Search over two coprime bases. For endpoints a³q and b³r with
q ∣ a² and r ∣ b², the upper cofactor r is forced by inversion modulo a³
whenever r < a³. This range is natural since r³ ≤ (b³r)² while
(a³q)³ ≤ (a³)⁵. The search needs just two divisibility tests per pair. -/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R2

def H1 : Prop :=
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ Nat.Coprime b a ∧
    let r := ((↑(b ^ 3 : ℕ) : ZMod (a ^ 3))⁻¹).val
    r ∣ b ^ 2 ∧ (b ^ 3 * r / a ^ 3) ∣ a ^ 2

/-- Exact integer lift of a modular inverse. -/
def H2 : Prop :=
  ∀ m x : ℕ, 1 < m → Nat.Coprime x m →
    let r := ((x : ZMod m)⁻¹).val
    m * (x * r / m) + 1 = x * r

section Proof

theorem inverse_lift : H2 := by
  intro m x hm hx
  let r := ((x : ZMod m)⁻¹).val
  have he : (↑(x * r) : ZMod m) = 1 := by
    rw [Nat.cast_mul]
    exact ZMod.mul_val_inv hx
  have hr := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_one'' (by omega)] at hr
  have h := Nat.mod_add_div (x * r) m
  rw [hr, add_comm] at h
  exact h

private theorem full_of_divisor (a q : ℕ) (h : q ∣ a ^ 2) :
    Nat.Full 3 (a ^ 3 * q) := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have ha : p ∣ a := by
    rcases hprime.dvd_mul.mp hd with h₁ | h₂
    · exact hprime.dvd_of_dvd_pow h₁
    · exact hprime.dvd_of_dvd_pow (h₂.trans h)
  exact (pow_dvd_pow_of_dvd ha 3).trans (dvd_mul_right _ _)

open OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1 in
theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1.H1 := by
  rintro ⟨a, b, ha, hb, hc, hr, hq⟩ lift
  let r := ((↑(b ^ 3 : ℕ) : ZMod (a ^ 3))⁻¹).val
  let q := b ^ 3 * r / a ^ 3
  have he : a ^ 3 * q + 1 = b ^ 3 * r :=
    lift (a ^ 3) (b ^ 3) (one_lt_pow₀ ha (by decide)) ((hc.pow_left 3).pow_right 3)
  have qp : 0 < q := Nat.pos_of_dvd_of_pos hq (by positivity : 0 < a ^ 2)
  have hn : 0 < a ^ 3 * q := by positivity
  have h₀ := full_of_divisor a q hq
  have h₁ : Nat.Full 3 (a ^ 3 * q + 1) := he.symm ▸ full_of_divisor b r hr
  have hl : 10000000000 < a ^ 3 * q := by
    exact lt_of_not_ge fun h => no_pair_le_1e10 ⟨_, hn, h, h₀, h₁⟩
  obtain ⟨K, u, hK, hu, hev, eq, _, hp⟩ :=
    elliptic_of_consecutive_full _ hn h₀ h₁
  exact ⟨K, u, _, hK, hu, hev, hl, eq, hp⟩

end Proof

end OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R2
