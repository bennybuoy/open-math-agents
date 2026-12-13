import OMAReductions.R_Erdos51_erdos_51_R1

namespace OMA.R_Erdos51_erdos_51_R1_H2_R2

open scoped Nat

/-- The constant and linear terms of a product give a lower bound. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℚ), (∀ p : ℕ, 0 ≤ f p) →
    1 + ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 + f p)

theorem linear_bound : H1 := by
  intro S f hf
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hs : 0 ≤ ∑ q ∈ S, f q := Finset.sum_nonneg fun q _ => hf q
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [hf p]))
    nlinarith [mul_nonneg (hf p) hs]

/-- Find a positive totient a for which every factorization into shifted
distinct primes and a cofactor supported on those primes has large weight.
For fixed a only primes p ≤ a + 1 can occur, and S determines b. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧
    ∀ (S : Finset ℕ) (b : ℕ), (∀ p ∈ S, Nat.Prime p) →
      b.primeFactors ⊆ S → φ n = b * ∏ p ∈ S, (p - 1) →
      (B : ℚ) ≤ ∑ p ∈ S, (1 : ℚ) / (p - 1 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos51_erdos_51_R1.H2 := by
  classical
  intro h1 h2 K
  obtain ⟨n, hn, hw⟩ := h2 K
  have he : ∃ m : ℕ, φ m = φ n := ⟨n, rfl⟩
  let m := Nat.find he
  have hm : φ m = φ n := Nat.find_spec he
  have ha := Nat.totient_pos.mpr hn
  refine ⟨φ n, m, ha, hm, ?_, fun k hk => Nat.find_min' he hk⟩
  have hm0 : m ≠ 0 := (Nat.totient_pos.mp (hm.symm ▸ ha : 0 < φ m)).ne'
  have hw' := hw m.primeFactors (m / ∏ p ∈ m.primeFactors, p)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd m)) hm0)
    (hm.symm.trans (Nat.totient_eq_div_primeFactors_mul m))
  have hl := h1 m.primeFactors (fun p => (1 : ℚ) / (p - 1 : ℕ))
    (fun _ => by positivity)
  have hprod : (K : ℚ) ≤ ∏ p ∈ m.primeFactors, (1 + (1 : ℚ) / (p - 1 : ℕ)) :=
    hw'.trans ((le_add_of_nonneg_left zero_le_one).trans hl)
  have hd : 0 < ∏ p ∈ m.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hr := mul_le_mul_of_nonneg_right hprod
    (show (0 : ℚ) ≤ ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℚ) by positivity)
  rw [← Finset.prod_mul_distrib] at hr
  have eq : ∀ p ∈ m.primeFactors,
      (1 + (1 : ℚ) / (p - 1 : ℕ)) * (p - 1 : ℕ) = p := by
    intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [add_mul, div_mul_cancel₀ _ (by exact_mod_cast (Nat.sub_pos_of_lt h).ne'),
      one_mul, Nat.cast_sub h.le, Nat.cast_one]
    ring
  rw [Finset.prod_congr rfl eq] at hr
  have ht : K * (∏ p ∈ m.primeFactors, (p - 1)) ≤ ∏ p ∈ m.primeFactors, p := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    exact hr
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [← hm, ← Nat.totient_mul_prod_primeFactors]
  simpa only [mul_left_comm, mul_assoc, mul_comm] using Nat.mul_le_mul_left (φ m) ht

end OMA.R_Erdos51_erdos_51_R1_H2_R2
