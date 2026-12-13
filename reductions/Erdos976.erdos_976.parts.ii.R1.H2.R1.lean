import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1

open Polynomial

namespace OMA.R_Erdos976_erdos_976_parts_ii_R1_H2_R1

/-- Pass to an arithmetic progression and divide out a constant so the resulting
polynomial has no fixed prime divisor. One can choose the residue by CRT and
use the square of the fixed divisor as the step. -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ (g : ℤ[X]) (a b : ℕ) (c : ℤ), 1 ≤ a ∧ Irreducible g ∧
      g.natDegree = f.natDegree ∧
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ (p : ℤ) ∣ g.eval (t : ℤ)) ∧
      ∀ t : ℕ, f.eval ((a * t + b : ℕ) : ℤ) = c * g.eval (t : ℤ)

/-- A dyadic prime-value conjecture for polynomials without local obstructions. -/
def H2 : Prop :=
  ∀ g : ℤ[X], Irreducible g → 2 ≤ g.natDegree →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ (p : ℤ) ∣ g.eval (t : ℤ)) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ t : ℕ, k ≤ t ∧ t ≤ 2 * k ∧ (g.eval (t : ℤ)).natAbs.Prime

/-- Eventually the leading term dominates the lower terms. -/
def H3 : Prop :=
  ∀ g : ℤ[X], 2 ≤ g.natDegree → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    t ^ g.natDegree ≤ 2 * (g.eval (t : ℤ)).natAbs

theorem main : H1 → H2 → H3 → OMA.R_Erdos976_erdos_976_parts_ii_R1.H2 := by
  intro h1 h2 h3 f hf hd
  obtain ⟨g, a, b, c, ha, hg, he, hlocal, hval⟩ := h1 f hf hd
  have dg : 2 ≤ g.natDegree := he.symm ▸ hd
  obtain ⟨K, hK⟩ := h2 g hg dg hlocal
  obtain ⟨T, hT⟩ := h3 g dg
  let D := 2 * a + b
  have hD : 0 < D := by unfold D; omega
  refine ⟨(2 * D) ^ f.natDegree * 2, (K + T + 1) * D, by change 0 < (2 * D) ^ f.natDegree * 2; positivity, ?_⟩
  intro n hn
  let k := n / D
  have hk : K + T + 1 ≤ k := (Nat.le_div_iff_mul_le hD).2 hn
  obtain ⟨t, ht, ht', hp⟩ := hK k (by omega)
  have ht1 : 1 ≤ t := by omega
  refine ⟨a * t + b, by exact le_trans (Nat.mul_le_mul ha ht1) (Nat.le_add_right _ _),
    ?_, (g.eval (t : ℤ)).natAbs, hp, ?_, ?_⟩
  · calc
      a * t + b ≤ a * (2 * k) + b * k :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ht') (Nat.le_mul_of_pos_right _ (by omega))
      _ = D * k := by unfold D; ring
      _ ≤ n := Nat.mul_div_le n D
  · rw [hval, Int.natCast_natAbs]
    exact dvd_mul_of_dvd_right (by simp) _
  · have hn' : n < (k + 1) * D := (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_succ_self k)
    have hnt : n ≤ 2 * D * t := by
      calc
        n ≤ (k + 1) * D := hn'.le
        _ ≤ (2 * t) * D := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * D * t := by ring
    have growth := hT t (by omega)
    rw [he] at growth
    calc
      n ^ f.natDegree ≤ (2 * D * t) ^ f.natDegree := Nat.pow_le_pow_left hnt _
      _ = (2 * D) ^ f.natDegree * t ^ f.natDegree := mul_pow _ _ _
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ growth

end OMA.R_Erdos976_erdos_976_parts_ii_R1_H2_R1
