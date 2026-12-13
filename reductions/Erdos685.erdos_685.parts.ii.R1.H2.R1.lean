import OMAReductions.R_Erdos685_erdos_685_parts_ii_R1

namespace OMA.R_Erdos685_erdos_685_parts_ii_R1_H2_R1

open Finset

private lemma bound (n k p : ℕ) (hp : p.Prime) (hk : k ≤ n)
    (hd : p ∣ n.choose k) : p ≤ n := by
  apply hp.dvd_factorial.mp
  rw [← Nat.choose_mul_factorial_mul_factorial hk]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

private lemma criterion (n k p : ℕ) (hp : p.Prime) (hk : k < p) :
    p ∣ n.choose k ↔ n % p < k := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at h
  rw [h.dvd_iff (dvd_refl p)]
  constructor
  · intro hd
    by_contra! he
    exact (Nat.mod_lt n hp.pos).not_ge (bound _ _ _ hp he hd)
  · intro he
    rw [Nat.choose_eq_zero_of_lt he]
    exact dvd_zero _

/-- Small primes and the upper endpoint are negligible. This follows from
π(k) = o(k) and a Mertens lower bound for the reciprocal sum at fixed a. -/
def H1 : Prop :=
  ∀ m a b : ℕ, 1 ≤ m → 2 ≤ a → 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
    Real.log (n : ℝ) ^ m ≤ (k : ℝ) → k ^ a ≤ n ^ (a - 1) →
      (((Icc 1 k).filter Nat.Prime).card : ℝ) + 1 ≤
        (1 / (b : ℝ)) * ((k : ℝ) * Erdos685.primeRecipSum k n)

/-- Uniform discrepancy of the initial residue intervals [0,k) over prime moduli. -/
def H2 : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ a b : ℕ, 2 ≤ a → 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
    Real.log (n : ℝ) ^ m ≤ (k : ℝ) → k ^ a ≤ n ^ (a - 1) →
      |(((Ioo k n).filter fun p => Nat.Prime p ∧ n % p < k).card : ℝ) -
        (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          (1 / (b : ℝ)) * ((k : ℝ) * Erdos685.primeRecipSum k n)

theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_ii_R1.H2 := by
  rintro hsmall ⟨m, hm, hres⟩
  refine ⟨m, hm, ?_⟩
  intro a b ha hb
  obtain ⟨N, hN⟩ := hsmall m a (2*b) hm ha (by omega)
  obtain ⟨M, hM⟩ := hres a (2*b) ha (by omega)
  refine ⟨max 1 (max N M), ?_⟩
  intro n hn k hlog hpow
  have hk : k ≤ n := by
    apply (Nat.pow_le_pow_iff_left (show a ≠ 0 by omega)).mp
    exact hpow.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  let S := (Ioo k n).filter fun p => Nat.Prime p ∧ n % p < k
  let T := (Icc 1 k).filter Nat.Prime
  let F := (n.choose k).primeFactors
  have lo : S ⊆ F := by
    intro p hp
    obtain ⟨hpk, hp, hr⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp,
      (criterion n k p hp (mem_Ioo.mp hpk).1).mpr hr, Nat.choose_ne_zero hk⟩
  have hi : F ⊆ insert n (S ∪ T) := by
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases (bound n k p hp hk hd).eq_or_lt with he | he
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    rcases le_or_gt p k with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, h⟩, hp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h, he⟩, hp,
        (criterion n k p hp h).mp hd⟩)
  have hl : (S.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card lo
  have hu : (F.card : ℝ) ≤ S.card + (T.card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hi).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le S T) 1))
  have hs := hN n (by omega) k hlog hpow
  have hr := abs_le.mp (hM n (by omega) k hlog hpow)
  rw [Nat.cast_mul, Nat.cast_ofNat, one_div, mul_inv_rev, inv_eq_one_div (b : ℝ)] at hs hr
  apply abs_le.mpr
  constructor <;> linarith

end OMA.R_Erdos685_erdos_685_parts_ii_R1_H2_R1
