import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1

-- Each distinct odd prime power contributes an even factor to the
-- unitary divisor sum, which equals twice n.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ n) →
    S.card ≤ padicValNat 2 n + 1

-- Bound the dyadic exponent in the exceptional regime where an odd
-- square divisor has prime base at most quadratic in that exponent.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → 128 ≤ q) →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n →
    p ≤ 526 * (padicValNat 2 n + 1) * (padicValNat 2 n + 4) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1.H2 := by
  intro hcount hbound
  obtain ⟨A, hA⟩ := hbound
  refine ⟨A + 1, ?_⟩
  intro n hn _ S hS hlo hlarge p hp
  have hc := hcount n hn S (by
    intro q hq
    obtain ⟨hqprime, hodd, hd⟩ := (hS q).mp hq
    exact ⟨hqprime, hodd, dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd⟩)
  by_contra! hsmall
  obtain ⟨hpp, hodd, hd⟩ := (hS p).mp hp
  have he := hA n hn (fun q hq ho hdiv => hlo q ((hS q).mpr ⟨hq, ho, hdiv⟩))
    p hpp hodd hd (hsmall.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 526 hc) (by omega)))
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1
