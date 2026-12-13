import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R7_H2_R2

/-- The two residues of powers of three modulo eight determine the exact cost. -/
def H1 : Prop :=
  ∀ b : ℕ, (1 + 3 ^ b).factorization 2 = 1 + b % 2

/-- A support bound for a divisibility test on prime powers coprime to six.
For each support and exponent vector there are only two trials. The parity
check and the valuation at three eliminate both missing exponents.
The upper cutoff excludes higher even multiples. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ 0 < e p) →
    ∀ i : ℕ, i < 2 →
    let Q := ∏ p ∈ S, p ^ e p
    let P := ∏ p ∈ S, (1 + p ^ e p)
    let a := P.factorization 2 + i
    let b := ((1 + 2 ^ a) * P).factorization 3
    let T := (1 + 3 ^ b) * ((1 + 2 ^ a) * P)
    4 ≤ a → 0 < b → b % 2 = i →
    Q ∣ T → T < 4 * (3 ^ b * (2 ^ a * Q)) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R2.H2 := by
  rintro hcost ⟨K, hK⟩
  have hf := (Set.finite_Iic (K + 2)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn _ ha hd hprod _ _
  have hnpos : 0 < n := hn.2
  have he : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∣ n := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hnpos.ne'⟩
  have ht : 2 ∈ n.primeFactors.erase 3 := mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hnpos.ne'⟩⟩
  let S := (n.primeFactors.erase 3).erase 2
  let a := n.factorization 2
  let b := n.factorization 3
  let P := ∏ p ∈ S, (1 + p ^ n.factorization p)
  let Q := ∏ p ∈ S, p ^ n.factorization p
  have hb : 0 < b := Nat.prime_three.factorization_pos_of_dvd hnpos.ne' hd
  have hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp'⟩ := mem_erase.mp hp
    obtain ⟨hp3, hp''⟩ := mem_erase.mp hp'
    obtain ⟨hpr, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp''
    refine ⟨hpr, ?_, hpr.factorization_pos_of_dvd hne hdiv⟩
    have := hpr.two_le
    have h4 : p ≠ 4 := by rintro rfl; revert hpr; decide
    omega
  have hN : 3 ^ b * (2 ^ a * Q) = n := by
    have h := prod_primeFactors_pow_self hnpos.ne'
    rw [← prod_erase_mul _ _ hm, ← prod_erase_mul _ _ ht] at h
    change Q * 2 ^ a * 3 ^ b = n at h
    rw [mul_comm Q, mul_comm _ (3 ^ b)] at h
    exact h
  have hT : (1 + 3 ^ b) * ((1 + 2 ^ a) * P) = 2 * n := by
    rw [← prod_erase_mul _ _ hm, ← prod_erase_mul _ _ ht] at hprod
    change P * (1 + 2 ^ a) * (1 + 3 ^ b) = 2 * n at hprod
    rw [mul_comm P, mul_comm _ (1 + 3 ^ b)] at hprod
    exact hprod
  have hp0 : P ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by positivity
  have h3 : ¬ 3 ∣ 1 + 3 ^ b := by
    intro h
    have : 3 ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow_self 3 hb.ne')).mpr h
    omega
  have h2 : ¬ 2 ∣ 1 + 2 ^ a := by
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow_self 2 (show a ≠ 0 by unfold a; omega))).mpr h
    omega
  have hB : ((1 + 2 ^ a) * P).factorization 3 = b := by
    have h := congrArg (fun m : ℕ => m.factorization 3) hT
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide), zero_add, zero_add] at h
    exact h
  have hD : P.factorization 2 + b % 2 = a := by
    have h := congrArg (fun m : ℕ => m.factorization 2) hT
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hp0, Nat.factorization_mul (by decide) hnpos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hcost b,
      Nat.factorization_eq_zero_of_not_dvd h2, Nat.prime_two.factorization_self] at h
    unfold a
    omega
  have hcard := hK S n.factorization hS (b % 2) (by omega)
  dsimp only at hcard
  rw [hD, hB, hT, hN] at hcard
  have hq : Q ∣ 2 * n := by
    rw [← hN]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  have hk := hcard (by unfold a; omega) hb rfl hq (by omega)
  have hc : n.primeFactors.card ≤ K + 2 := by
    have := card_erase_add_one hm
    have := card_erase_add_one ht
    unfold S at hk
    omega
  apply hA
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R3
