import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4

/-!
Trace the odd prime divisors of a unitary perfect number down through the
predecessor map p ↦ (p+1)/2. Fermat's little theorem bounds each chain
in terms of its least member. Above 3, the chain can start only at a prime
with composite predecessor, or at a prime of even exponent whose prime
predecessor is missing from n.
-/

-- Credit: @bennybuoy
open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1

-- The Fermat obstruction for Cunningham chains is also used in R1.H2.R1.H1.R2.H2.R1.
private lemma chain_obstruction {b : ℕ} (hb : b.Prime) (hodd : 2 < b) :
    ¬ (2 ^ (b - 1) * (b - 1) + 1).Prime := by
  have hcop : Nat.Coprime 2 b := (Nat.prime_two.coprime_iff_not_dvd).mpr
    (hb.odd_of_ne_two (by omega)).not_two_dvd_nat
  have hmod := Nat.ModEq.pow_card_sub_one_eq_one hb hcop
  have hd : b ∣ 2 ^ (b - 1) * (b - 1) + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      2 ^ (b - 1) * (b - 1) + 1 ≡ 1 * (b - 1) + 1 [MOD b] :=
        (hmod.mul_right _).add_right _
      _ ≡ 0 [MOD b] := by simp [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  intro hp
  have heq := (Nat.dvd_prime hp).mp hd
  have hpow : 2 ≤ 2 ^ (b - 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases heq with h | h
  · omega
  · nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b),
        Nat.mul_le_mul_right (b - 1) hpow]

-- Descending through prime predecessors writes q as a term of a chain
-- starting at b. The Fermat obstruction bounds the index by b-2.
private lemma chain_start {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ 2 < q)
    (q : ℕ) (hq : q ∈ P) :
    ∃ b ∈ P, (b + 1) / 2 ∉ P ∧ ∃ i < b - 1, q = 2 ^ i * (b - 1) + 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨hp, hbig⟩ := hP q hq
    by_cases hpred : (q + 1) / 2 ∈ P
    · obtain ⟨b, hb, hroot, i, hi, hval⟩ := ih ((q + 1) / 2) (by omega) hpred
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      have hd : q + 1 = 2 * ((q + 1) / 2) := by omega
      rw [hval] at hd
      have hnext : q = 2 ^ (i + 1) * (b - 1) + 1 := by
        rw [pow_succ]
        nlinarith only [hd]
      have hne : i + 1 ≠ b - 1 := by
        intro he
        rw [he] at hnext
        exact chain_obstruction (hP b hb).1 (hP b hb).2 (hnext ▸ hp)
      exact ⟨b, hb, hroot, i + 1, by omega, hnext⟩
    · exact ⟨q, hq, hpred, 0, by omega, by simp [Nat.sub_add_cancel (by omega : 1 ≤ q)]⟩

private lemma half_dvd_of_odd_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (he : Odd (n.factorization p)) :
    (p + 1) / 2 ∣ n := by
  have hd := dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm 1] at hd
  have hpow : p + 1 ∣ p ^ n.factorization p + 1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow p 1
  obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  apply (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  simpa only [show 2 * ((p + 1) / 2) = p + 1 by omega] using hpow.trans hd

-- Bound prime divisors p whose predecessor (p+1)/2 is composite.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∀ p ∈ n.primeFactors, 2 < p → ¬ ((p + 1) / 2).Prime → p ≤ B

-- Bound repeated primes of even exponent above a missing prime predecessor.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∀ p ∈ S, Even (n.factorization p) →
      ((p + 1) / 2).Prime → ¬ (p + 1) / 2 ∣ n → p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4.H2 := by
  classical
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let D := max 3 (max B C)
  let K := 2 ^ D * D + 2
  have hf := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨M, hM⟩ := hf.bddAbove
  refine ⟨M, ?_⟩
  intro n hn hsq S hS hbad
  let P := n.primeFactors.filter (fun p => 2 < p)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p := by
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt⟩
  have hroot (b : ℕ) (hb : b ∈ P) (hout : (b + 1) / 2 ∉ P) : b ≤ D := by
    obtain ⟨hm, hlt⟩ := mem_filter.mp hb
    have hp := (hP b hb).1
    by_cases hsmall : b ≤ 3
    · exact hsmall.trans (le_max_left _ _)
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    by_cases hprime : ((b + 1) / 2).Prime
    · have hmissing : ¬ (b + 1) / 2 ∣ n := fun hd => hout
        (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn.2.ne'⟩, by omega⟩)
      have he : Even (n.factorization b) := by
        rcases Nat.even_or_odd (n.factorization b) with h | h
        · exact h
        · exact (hmissing (half_dvd_of_odd_exponent hn hm (by omega) h)).elim
      have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
      have hbS : b ∈ S := by
        obtain ⟨j, hj⟩ := he
        exact (hS b).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      exact (hC n hn hsq S hS hbad b hbS he hprime hmissing).trans
        ((le_max_right B C).trans (le_max_right 3 _))
    · exact (hB n hn hsq S hS hbad b hm hlt hprime).trans
        ((le_max_left B C).trans (le_max_right 3 _))
  have hcover : n.primeFactors ⊆ range K := by
    intro q hq
    apply mem_range.mpr
    by_cases hq2 : 2 < q
    · obtain ⟨b, hb, hout, i, hi, hval⟩ := chain_start hP q (mem_filter.mpr ⟨hq, hq2⟩)
      have hbD := hroot b hb hout
      have hpow : 2 ^ i ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul hpow (show b - 1 ≤ D by omega)
      dsimp [K]
      omega
    · have hD : 3 ≤ D := le_max_left _ _
      have hpos : 0 < 2 ^ D := by positivity
      have := Nat.mul_le_mul_right D (show 1 ≤ 2 ^ D by omega)
      dsimp [K]
      omega
  have hcard : n.primeFactors.card ≤ K := by simpa using card_le_card hcover
  exact (Nat.div_le_self _ _).trans (hM (Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hcard) ⟨hn, rfl⟩))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1
