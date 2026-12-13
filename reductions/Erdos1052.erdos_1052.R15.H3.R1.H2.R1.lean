import OMAReductions.R_Erdos1052_erdos_1052_R15_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R15_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R15 hiding H1 H2 H3 main

/-- Modulo three every block must be 1, so the shifted product is
(-1)^card while twice the original product is -1. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ → ℕ), ¬ 3 ∣ ∏ p ∈ S, b p →
    ∏ p ∈ S, (1 + b p) = 2 * ∏ p ∈ S, b p →
    (∀ p ∈ S, b p % 3 = 1) ∧ Odd S.card

lemma prod_residue (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (h : ∀ p ∈ S, f p ≡ c [MOD 3]) :
    (∏ p ∈ S, f p) ≡ c ^ S.card [MOD 3] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a S ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact (h a (mem_insert_self _ _)).mul (ih fun p hp => h p (mem_insert_of_mem hp))

theorem residue_parity : H1 := by
  intro S b hn he
  have hs : ¬ 3 ∣ ∏ p ∈ S, (1 + b p) := by
    rw [he]
    exact fun hd => hn (((by decide : Nat.Prime 3).dvd_mul.mp hd).resolve_left (by decide))
  have hr : ∀ p ∈ S, b p % 3 = 1 := by
    intro p hp
    have h := mt (fun hd : 3 ∣ b p => hd.trans (dvd_prod_of_mem b hp)) hn
    have h' := mt (fun hd : 3 ∣ 1 + b p =>
      hd.trans (dvd_prod_of_mem (fun i => 1 + b i) hp)) hs
    omega
  refine ⟨hr, ?_⟩
  have hbase := prod_residue S b 1 hr
  rw [one_pow] at hbase
  have hshift := prod_residue S (fun p => 1 + b p) 2 (fun p hp =>
    (Nat.ModEq.refl 1).add (show b p ≡ 1 [MOD 3] from hr p hp))
  rw [he] at hshift
  rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ho
  · rw [hk, ← two_mul, pow_mul] at hshift
    have hh := ((Nat.ModEq.refl 2).mul hbase).symm.trans
      (hshift.trans ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k))
    rw [one_pow] at hh
    exact absurd hh (by decide)
  · exact ho


/-- Bound the size of odd-cardinality systems by local equations alone.
At each odd prime the incoming multiplicities must sum to its label.
This includes zero labels outside the support. No balance at 2 is imposed. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ e : ℕ →₀ ℕ, 36 ≤ e 2 → e 2 % 4 = 0 →
    Odd e.support.card →
    (∀ p ∈ e.support, Nat.Prime p ∧ p ≠ 5 ∧ p ^ e p % 3 = 1) →
    (∀ q : ℕ, Nat.Prime q → q ≠ 2 →
      ∑ p ∈ e.support, (1 + p ^ e p).factorization q = e q) →
    e.support.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R15_H3_R1.H2 := by
  rintro hmod ⟨K, hK⟩
  have hf := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  rintro n ⟨hn, he⟩ h3 h5 ha hb _ _ _ _ _
  have hu : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', ← Finset.sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at he
    omega
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hu, rfl⟩, rfl⟩
  have hp := prod_primeFactors_pow_self hn.ne'
  obtain ⟨hres, hodd⟩ := hmod n.primeFactors (fun p => p ^ n.factorization p)
    (by rw [hp]; exact h3) (by rw [hp]; exact he)
  rw [← Nat.factorization_def n Nat.prime_two] at ha hb
  refine hK n.factorization hb ha hodd ?_ ?_
  · intro p h
    exact ⟨Nat.prime_of_mem_primeFactors h, fun eq => h5 (eq ▸ Nat.dvd_of_mem_primeFactors
      (show p ∈ n.primeFactors from h)), hres p h⟩
  · intro q hq hne
    have hz : ¬ q ∣ 2 := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    have hfq := congrArg (fun m : ℕ => m.factorization q) he
    rw [Nat.factorization_prod (fun _ _ => by positivity),
      Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hz, zero_add] at hfq
    simpa using hfq

end OMA.R_Erdos1052_erdos_1052_R15_H3_R1_H2_R1
