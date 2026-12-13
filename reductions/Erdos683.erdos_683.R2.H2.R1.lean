import OMAReductions.R_Erdos683_erdos_683_R2

namespace OMA.R_Erdos683_erdos_683_R2_H2_R1

private theorem raiseBound (k y d m : ℕ) (hky : k ≤ y) (hd : d ≤ m)
    (h : k ^ (d + 1) ≤ y ^ d) : k ^ (m + 1) ≤ y ^ m := by
  induction m, hd using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [pow_succ k (m + 1), pow_succ y m]
    exact Nat.mul_le_mul ih hky

private theorem bounded (k y m : ℕ) (hk : 0 < k) (hy : k < y) (hm : k ^ 2 ≤ m) :
    k ^ (m + 1) ≤ y ^ m := by
  have aux (r : ℕ) : (k + r) * k ^ r ≤ k * y ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, ← mul_assoc k (y ^ r)]
      calc
        _ ≤ (k + r) * k ^ r * (k + 1) := by
          rw [show k + r.succ = k + r + 1 by omega]
          nlinarith [Nat.zero_le (r * k ^ r)]
        _ ≤ _ := Nat.mul_le_mul ih hy
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [pow_succ]
  calc
    _ = k ^ 2 * k ^ m := by ring
    _ ≤ (k + m) * k ^ m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := aux m

/-- Sylvester–Schur supplies a strict gap even for bounded k. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < k → 2 * k ≤ n → k < Erdos683.P n k

/-- Eventually every interval ending at n of length at least n^(2/3) contains a prime. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → 2 * k ≤ n → n ^ 2 ≤ k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ n - k < p ∧ p ≤ n

/-- Beyond k^(3/2), a run of k consecutive y-smooth numbers forces
a power saving in its length relative to y. -/
def H3 : Prop :=
  ∃ d K : ℕ, 0 < d ∧ ∀ n k y : ℕ, K ≤ k → k ≤ y → k ^ 3 < n ^ 2 →
    (∀ i p : ℕ, i < k → p.Prime → p ∣ n - i → p ≤ y) →
    k ^ (d + 1) ≤ y ^ d

theorem main : H1 → H2 → H3 → OMA.R_Erdos683_erdos_683_R2.H2 := by
  rintro hs ⟨A, ha⟩ ⟨d, B, hd, hb⟩
  refine ⟨d + (A + B) ^ 2, by omega, ?_⟩
  rintro n k ⟨hk, hn⟩
  have hn' : 2 * k ≤ n := by omega
  have hy := hs n k hk hn'
  have bound (p : ℕ) (hp : p.Prime) (h : p ∣ n.choose k) : p ≤ Erdos683.P n k := by
    exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr
      ⟨hp, h, (Nat.choose_pos (by omega : k ≤ n)).ne'⟩)
  by_cases hsmall : k ≤ A + B
  · exact Or.inr (bounded k _ _ hk hy ((Nat.pow_le_pow_left hsmall 2).trans (by omega)))
  by_cases hnear : n ^ 2 ≤ k ^ 3
  · obtain ⟨p, hp, hl, hu⟩ := ha n k (by omega) hn' hnear
    exact Or.inl (hl.trans_le (bound p hp (hp.dvd_choose (by omega) hl hu)))
  right
  apply raiseBound k _ d _ hy.le (by omega)
  apply hb n k _ (by omega) hy.le (by omega)
  intro i p hi hp hdiv
  by_cases hpk : p ≤ k
  · exact hpk.trans hy.le
  have hprod : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact hdiv.trans (Finset.dvd_prod_of_mem (fun j => n - j) (Finset.mem_range.mpr hi))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  exact bound p hp ((hp.dvd_mul.mp hprod).resolve_left (fun h => hpk (hp.dvd_factorial.mp h)))

end OMA.R_Erdos683_erdos_683_R2_H2_R1
