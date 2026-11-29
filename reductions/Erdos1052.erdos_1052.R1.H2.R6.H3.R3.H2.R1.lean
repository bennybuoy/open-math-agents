import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3_H2_R1

/-- Only finitely many primes can occur as the multiplier of the lower order. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n q b p r : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 3 < b → padicValNat 2 n = q * b →
    q ∣ 2 ^ b + 1 → p ∈ n.primeFactors → r ∈ n.primeFactors →
    orderOf (2 : ZMod p) = 2 * b → orderOf (2 : ZMod r) = 2 * (q * b) →
    q ≤ Q

/-- At each fixed multiplier prime, the higher order is bounded.
The bound is allowed to depend on that prime. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n b p r : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 3 < b → padicValNat 2 n = q * b →
    q ∣ 2 ^ b + 1 → p ∈ n.primeFactors → r ∈ n.primeFactors →
    orderOf (2 : ZMod p) = 2 * b → orderOf (2 : ZMod r) = 2 * (q * b) →
    orderOf (2 : ZMod r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3.H2 := by
  rintro ⟨Q, hQ⟩ hlocal
  choose B hB using hlocal
  refine ⟨(∑ i ∈ Finset.range (Q + 1), B i) + 2, ?_⟩
  intro n q b p r hn hq ho hb ha hd hp hr hl hh
  have hsmall := hQ n q b p r hn hq ho hb ha hd hp hr hl hh
  have horder := hB q n b p r hn hq ho hb ha hd hp hr hl hh
  have hm : q ∈ Finset.range (Q + 1) := Finset.mem_range.mpr (by omega)
  have hsum := Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le (B i)) hm
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3_H2_R1
