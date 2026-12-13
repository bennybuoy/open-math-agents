import OMAReductions.R_Erdos454_erdos_454_R1

/-!
Take the last minimizer of p(m) - s*m for an integral slope s.
The supporting line gives a weak lower bound on the left and a strict
one on the right. When all its ordinates are 1 modulo (B+2)!,
each positive vertical offset d < B on the right is ruled out by
the divisor d+1. This even handles chords beyond the short range.

The remaining conjectural input concerns a single residue class of
contact primes as the slope varies. It may be stronger than the original
problem. Existence of a last minimizer alone follows from p(m)/m → ∞
and gives no such residue information.
-/

namespace OMA.R_Erdos454_erdos_454_R1_H2_R1

/-- Elementary prime-free intervals following factorial multiples plus one. -/
def H1 : Prop := ∀ B x q : ℕ, 1 < x → Nat.factorial (B + 2) ∣ x - 1 →
    Nat.Prime q → x < q → x + B ≤ q

/-- For each modulus, arbitrarily late rightmost contacts of lower supporting
lines of slope divisible by the modulus have contact prime 1 modulo it. -/
def H2 : Prop := ∀ M : ℕ, 2 ≤ M → ∃ᶠ n in Filter.atTop,
    M ∣ Nat.nth Nat.Prime n - 1 ∧ ∃ s : ℕ, M ∣ s ∧
      (∀ m : ℕ, Nat.nth Nat.Prime n + s * m ≤ Nat.nth Nat.Prime m + s * n) ∧
      (∀ m : ℕ, n < m → Nat.nth Nat.Prime n + s * m < Nat.nth Nat.Prime m + s * n)

theorem factorial_intervals : H1 := by
  intro B x q hx hd hq hlt
  by_contra h
  let k := q - x + 1
  have hk : k ∣ Nat.factorial (B + 2) :=
    Nat.dvd_factorial (by unfold k; omega) (by unfold k; omega)
  have hdiv : k ∣ q := by
    have he : q = x - 1 + k := by unfold k; omega
    rw [he]
    exact dvd_add (hk.trans hd) (dvd_refl k)
  rcases (Nat.dvd_prime hq).mp hdiv with h1 | h2 <;> unfold k at * <;> omega

theorem main : H1 → H2 → OMA.R_Erdos454_erdos_454_R1.H2 := by
  intro hgap hcontact B
  have hm : 2 ≤ Nat.factorial (B + 2) := by
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (by omega))
  refine (hcontact _ hm).mono ?_
  rintro n ⟨hn, s, hs, hweak, hstrict⟩ i hi _
  have hp : ∀ j : ℕ, Nat.Prime (Nat.nth Nat.Prime j) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime
  have hn2 := (hp n).two_le
  have hr := hstrict (n + i) (by omega)
  rw [Nat.mul_add] at hr
  have hd : Nat.factorial (B + 2) ∣ Nat.nth Nat.Prime n + s * i - 1 := by
    rw [show Nat.nth Nat.Prime n + s * i - 1 = Nat.nth Nat.Prime n - 1 + s * i by omega]
    exact dvd_add hn (dvd_mul_of_dvd_left hs i)
  have hright := hgap B _ _ (by omega) hd (hp (n + i)) (by omega)
  have hl := hweak (n - i)
  have hmul := Nat.mul_le_mul_left s (show n ≤ n - i + i by omega)
  rw [Nat.mul_add] at hmul
  have heq : (Prime : ℕ → Prop) = Nat.Prime := funext fun j => propext Nat.prime_iff.symm
  rw [heq]
  omega

end OMA.R_Erdos454_erdos_454_R1_H2_R1
