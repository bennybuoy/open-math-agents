import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R1

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H1_R1
open Filter Finset

/-- Removing a gcd leaves a smooth quotient if the other argument
absorbs all prime powers above the cutoff. -/
def H1 : Prop := ∀ i x y : ℕ, 0 < x → 0 < y →
    (∀ p a : ℕ, p.Prime → i < p → 0 < a → p^a ∣ x → p^a ∣ y) →
    ∀ q : ℕ, q.Prime → q ∣ x / Nat.gcd x y → q ≤ i

/-- On the simultaneous smooth quotients, seek a carry strictly above
the valuation of a shifted integer. At shift zero the reduced denominator
of j/n is already i-smooth. -/
def H2 : Prop := ∀ i : ℕ, 2 ≤ i → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, i < j → j ≤ n/2 →
    n ≤ j^3 → n^i ≤ n^(Nat.primeCounting i)*j^i →
    Nat.primesLE n = Nat.primesLE (n-i) →
    (∀ r : ℕ, r < i → ∀ q : ℕ, q.Prime →
      q ∣ (n-r) / Nat.gcd (n-r) (j.descFactorial (r+1)) → q ≤ i) →
    ∃ r p b : ℕ, r < i ∧ p.Prime ∧ i < p ∧ p ∣ n-r ∧
      (n-r).factorization p < b ∧ n % p^b < j % p^b

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_szekeres_strengthening_R1.H1 := by
  intro smooth high i hi
  filter_upwards [high i hi] with n hn
  intro j hij hj hc hw he
  have residue : ∀ r d : ℕ, r < i → i < d → d ∣ n-r → n % d = r := by
    intro r d hr hd hdiv
    have h : r % d = n % d := (Nat.modEq_iff_dvd' (by omega : r ≤ n)).2 hdiv
    rw [Nat.mod_eq_of_lt (by omega : r < d)] at h
    exact h.symm
  by_contra bad
  apply bad
  have hs : ∀ r : ℕ, r < i → ∀ q : ℕ, q.Prime →
      q ∣ (n-r) / Nat.gcd (n-r) (j.descFactorial (r+1)) → q ≤ i := by
    intro r hr
    apply smooth i (n-r) (j.descFactorial (r+1)) (by omega)
    · rw [Nat.descFactorial_eq_prod_range]
      exact Finset.prod_pos fun s h => by have := mem_range.mp h; omega
    intro p a hp hip ha hd
    have hpow : i < p^a := hip.trans_le (Nat.le_self_pow (by omega) _)
    have hres := residue r (p^a) hr hpow hd
    have hsmall : j % p^a ≤ r := by
      by_contra! h
      exact bad ⟨p,a,a,hp,hip,ha,ha,by rw [hres,Nat.mod_eq_of_lt hpow]; exact hr,
        by rw [hres]; exact h⟩
    rw [Nat.descFactorial_eq_prod_range]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun s => j-s)
      (mem_range.mpr (show j % p^a < r+1 by omega)))
    exact (Nat.modEq_iff_dvd' (Nat.mod_le j (p^a))).1 (by
      change j % p^a % p^a = j % p^a
      rw [Nat.mod_mod])
  obtain ⟨r,p,b,hr,hp,hip,hd,hb,hcarry⟩ := hn j hij hj hc hw he hs
  exact ⟨p,1,b,hp,hip,by decide,by omega,by
    rw [pow_one,residue r p hr hip hd,Nat.mod_eq_of_lt hip]
    exact hr,hcarry⟩
end OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H1_R1
