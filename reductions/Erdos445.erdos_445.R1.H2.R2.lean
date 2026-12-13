import OMAReductions.R_Erdos445_erdos_445_R1

namespace OMA.R_Erdos445_erdos_445_R1_H2_R2

open Finset

/-- Elementary scale selection by taking the largest admissible integer.
The next integer fails the power test. -/
def H1 : Prop :=
  ∀ k p : ℕ, 1 ≤ k → 2 ^ (2 * k) < p →
    ∃ L : ℕ, (2 * L) ^ (2 * k) < p ^ (k + 1) ∧
      p ^ (k + 1) ≤ (2 * (L + 1)) ^ (2 * k)

/-- Exceptional-set estimate at the half scale. This allows up to L
bad starts in arbitrary positions and asks for no pointwise lower bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
    ∀ L : ℕ, p ^ (k + 1) ≤ (2 * (L + 1)) ^ (2 * k) →
      (((range (p + L)).filter fun s =>
        ∀ i ∈ range L, ∀ j ∈ range L,
          ¬ ((s + i + 1) * (s + j + 1) ≡ 1 [MOD p]))).card ≤ L

lemma scale_exists : H1 := by
  intro k p hk hp
  have hn : 2 * k ≠ 0 := by omega
  have ex : ∃ n : ℕ, p ^ (k + 1) ≤ (2 * n) ^ (2 * k) := by
    refine ⟨p ^ (k + 1), le_trans ?_ (Nat.le_self_pow hn _)⟩
    omega
  have hit := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he, mul_zero, zero_pow hn] at hit
    have pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp
    exact False.elim ((Nat.pow_pos pos).not_ge hit)
  | succ L =>
    rw [he] at hit
    exact ⟨L, lt_of_not_ge (Nat.find_min ex (show L < Nat.find ex by omega)), hit⟩

theorem main : H1 → H2 → OMA.R_Erdos445_erdos_445_R1.H2 := by
  intro scale estimate k hk
  obtain ⟨P, hP⟩ := estimate k hk
  refine ⟨max P (2 ^ (2 * k) + 1), ?_⟩
  intro p hp prime r hr
  obtain ⟨L, hsmall, hlarge⟩ := scale k p hk (by omega)
  have bound := hP p (by omega) prime L hlarge
  by_contra missing
  have sub : Icc r (r + L) ⊆ ((range (p + L)).filter fun s =>
        ∀ i ∈ range L, ∀ j ∈ range L,
          ¬ ((s + i + 1) * (s + j + 1) ≡ 1 [MOD p])) := by
    intro s hs
    obtain ⟨lo, hi⟩ := mem_Icc.mp hs
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro i hi' j hj' inv
    have il := mem_range.mp hi'
    have jl := mem_range.mp hj'
    apply missing
    exact ⟨s + i + 1, s + j + 1, by omega,
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hsmall,
      by omega, lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hsmall, inv⟩
  have count := (card_le_card sub).trans bound
  rw [Nat.card_Icc] at count
  omega

end OMA.R_Erdos445_erdos_445_R1_H2_R2
