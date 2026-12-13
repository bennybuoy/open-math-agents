import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R3

private theorem full_factor {a b m : ℕ} (hc : a.Coprime b)
    (lo : m ^ 3 ∣ a * b) (hi : a * b ∣ m ^ 5) : Nat.Full 3 a := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hm : p ∣ m := hprime.dvd_of_dvd_pow
    (dvd_trans (dvd_mul_of_dvd_left hd b) hi)
  exact ((hc.coprime_dvd_left hd).pow_left 3).dvd_of_dvd_mul_right
    (dvd_trans (pow_dvd_pow_of_dvd hm 3) lo)

/-- Extract the maximal cube of a single 3-full integer. In prime
factorizations the base has exponents v / 3 and the core has v % 3. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → Nat.Full 3 t →
    ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ a * x ^ 3 = t ∧
      ∀ p ∈ a.primeFactors, p ∣ x ∧ ¬ p ^ 3 ∣ a

/-- Search the nonzero residues r for which -r is idempotent modulo m³.
By CRT one need only choose 0 or -1 at each prime power of m³.
Keep a residue if the carry r(r+1)/m³ divides m².
The upper divisibility bound comes from taking m = XY in the original
equation, since a cubefree core supported on X divides X².
Then r² < m⁵ ≤ m⁶, so no higher lifts need be searched. -/
def H2 : Prop :=
  ∃ m : ℕ, 1 < m ∧ ∃ r : ℕ, 0 < r ∧ r < m ^ 3 ∧
    m ^ 3 ∣ r * (r + 1) ∧ r * (r + 1) / m ^ 3 ∣ m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2 := by
  rintro extract ⟨m, _, r, hr, _, lo, carry⟩
  have hi : r * (r + 1) ∣ m ^ 5 := by
    have h := mul_dvd_mul_left (m ^ 3) carry
    rw [Nat.mul_div_cancel' lo, ← pow_add] at h
    exact h
  have hc : r.Coprime (r + 1) := Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨a, x, ha, hx, ex, ax⟩ := extract r hr (full_factor hc lo hi)
  rw [mul_comm r (r + 1)] at lo hi
  obtain ⟨b, y, hb, hy, ey, by'⟩ :=
    extract (r + 1) (Nat.succ_pos _) (full_factor hc.symm lo hi)
  have da : a ∣ r := ⟨x ^ 3, ex.symm⟩
  have db : b ∣ r + 1 := ⟨y ^ 3, ey.symm⟩
  exact ⟨a, b, x, y, ha, hb, hx, hy, (hc.coprime_dvd_left da).coprime_dvd_right db,
    ax, by', by rw [ex, ey]⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R3
