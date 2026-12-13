import OMAReductions.R_Erdos1052_erdos_1052_R22_H2_R1

/-!
Split the incoming multiplicities at repeated odd primes into pairs and
unpaired copies. The dominant regime forces at least half the binary budget
into this product. It suffices to save a fixed fraction of the budget across
the two parts. The estimates below allow both parts to grow exponentially
in the dyadic exponent, with independent constant losses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R22_H2_R1_H2_R1

/-- Control the product of receivers with odd incoming multiplicity. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (∀ p : ℕ, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
      (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) →
    let T := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
    let v := fun p : ℕ => ((1 + 2 ^ padicValNat 2 n) * ∏ q ∈ S, (1 + q)).factorization p
    let C := ∑ p ∈ S, (1 + p).factorization 2
    let L := Nat.clog 2 (∏ p ∈ T, p ^ v p)
    C + L = padicValNat 2 n + 1 → C ≤ L →
    4 * Nat.clog 2 ((∏ p ∈ T, p ^ (v p % 2))) ≤ padicValNat 2 n + K

/-- Control the square root of the largest square dividing the transfer. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (∀ p : ℕ, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
      (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) →
    let T := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
    let v := fun p : ℕ => ((1 + 2 ^ padicValNat 2 n) * ∏ q ∈ S, (1 + q)).factorization p
    let C := ∑ p ∈ S, (1 + p).factorization 2
    let L := Nat.clog 2 (∏ p ∈ T, p ^ v p)
    C + L = padicValNat 2 n + 1 → C ≤ L →
    9 * Nat.clog 2 ((∏ p ∈ T, p ^ (v p / 2))) ≤ padicValNat 2 n + K

/-- Rounding the two logarithms separately gives an upper bound. -/
def H3 : Prop :=
  ∀ (T : Finset ℕ) (v : ℕ → ℕ), Nat.clog 2 ((∏ p ∈ T, p ^ (v p))) ≤
    Nat.clog 2 ((∏ p ∈ T, p ^ (v p % 2))) + 2 * Nat.clog 2 ((∏ p ∈ T, p ^ (v p / 2)))

theorem splitting : H3 := by
  intro T v
  have he : (∏ p ∈ T, p ^ (v p)) = (∏ p ∈ T, p ^ (v p % 2)) * (∏ p ∈ T, p ^ (v p / 2)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [he, Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add,
    Nat.mul_comm 2 (Nat.clog _ _), pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R22_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hs
  refine ⟨9 * A + 8 * B, ?_⟩
  intro n hn ha S hS C supply D hb hc
  let T := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
  let v := fun p : ℕ => ((1 + 2 ^ padicValNat 2 n) * ∏ q ∈ S, (1 + q)).factorization p
  let L := Nat.clog 2 (∏ p ∈ T, p ^ v p)
  have hd : padicValNat 2 n + 1 ≤ L + L :=
    hb.symm.trans_le (Nat.add_le_add_right hc _)
  change L ≤ _
  have hu := hA n S hn ha hS hb hc
  have hp := hB n S hn ha hS hb hc
  have hl := hs T v
  change 4 * Nat.clog 2 (∏ p ∈ T, p ^ (v p % 2)) ≤ padicValNat 2 n + A at hu
  change 9 * Nat.clog 2 (∏ p ∈ T, p ^ (v p / 2)) ≤ padicValNat 2 n + B at hp
  unfold L at hd ⊢
  omega

end OMA.R_Erdos1052_erdos_1052_R22_H2_R1_H2_R1
