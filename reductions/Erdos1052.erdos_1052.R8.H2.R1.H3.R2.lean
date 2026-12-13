import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H3_R2

open Finset OMA.R_Erdos1052_erdos_1052_R8_H2_R1

/-- Fixed length multiplicative Egyptian fractions. The entries need not be prime powers.
One can induct on k by bounding the smallest entry and removing it. -/
def H1 : Prop :=
  ∀ k : ℕ, {s : Finset ℕ | s.card ≤ k ∧ (∀ x ∈ s, 0 < x) ∧
    (∏ x ∈ s, (1 + x)) = 2 * ∏ x ∈ s, x}.Finite

/-- Uniform support bound in the branch containing 3. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    6 ≤ padicValNat 2 n → Even (padicValNat 2 n) → 3 ∣ n →
    n.primeFactors.card ≤ k

/-- Uniform support bound in the branch where every prime power is 1 modulo 3.
The Fermat seed forces a squared prime in this branch. -/
def H3 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    6 ≤ padicValNat 2 n → Even (padicValNat 2 n) →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1) →
    (∃ r ∈ n.primeFactors.erase 2, r % 3 = 2 ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧ r ^ 2 ∣ n) →
    n.primeFactors.card ≤ k

lemma residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : ¬ 3 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have h3 : Nat.Prime 3 := by decide
  have hd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hz : ¬ 3 ∣ p ^ n.factorization p := fun d => h (d.trans hd)
  have ht : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro d
    have e : 3 ∣ 2 * n := by
      rw [← prod_eq_two_mul hn]
      exact d.trans (dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
    exact h ((h3.dvd_mul.mp e).resolve_left (by decide))
  rw [Nat.dvd_iff_mod_eq_zero] at hz ht
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R8_H2_R1.H3 := by
  rintro hf ⟨a, ha⟩ ⟨b, hb⟩
  refine ((hf (max a b)).image (fun s : Finset ℕ => ∏ x ∈ s, x)).subset ?_
  rintro n ⟨hn, hl, he, _, _, _, r, hr, hm, hd⟩
  have hpos : 0 < n := hn.2
  have hc : n.primeFactors.card ≤ max a b := by
    by_cases h : 3 ∣ n
    · exact (ha n hn hl he h).trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    refine hb n hn hl he (residue hn h) ⟨r, hr, hm, hd, ?_⟩
    have hr' := (mem_erase.mp hr).2
    have hpow := residue hn h r hr'
    have hle := ((Nat.prime_of_mem_primeFactors hr').dvd_iff_one_le_factorization
      hpos.ne').mp (Nat.dvd_of_mem_primeFactors hr')
    have hne : n.factorization r ≠ 1 := by
      intro e
      rw [e, pow_one, hm] at hpow
      contradiction
    exact (pow_dvd_pow r (show 2 ≤ n.factorization r by omega)).trans (Nat.ordProj_dvd n r)
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hi : Set.InjOn f (n.primeFactors : Set ℕ) := prime_pow_injOn (Subset.refl _)
  have hv : (∏ x ∈ n.primeFactors.image f, x) = n := by
    rw [prod_image hi]
    exact prod_primeFactors_pow_self hpos.ne'
  refine ⟨n.primeFactors.image f, ⟨card_image_le.trans hc, ?_, ?_⟩, hv⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [hv, prod_image hi]
    exact prod_eq_two_mul hn

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H3_R2
