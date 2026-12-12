import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1

/-!
For deficiency two the other k - 2 terms each supply a prime larger than k
to the binomial coefficient. This gives the unconditional bound k² ≤ 8n.

Split at (⌊log₂ n⌋)³ = k². Below the cutoff we only need a prime detecting
a carry in the units digit. Above it we only need separation of translated
divisors of entries in a weighted Pascal row. The cutoff puts the first
question in a subexponential range and the second at superpolynomial heights.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H1_R1

open Nat Finset Erdos1093
open OMA.R_Erdos1093_erdos_1093_parts_ii_R1

/-- Divisibility obtained by marking one position in a binomial coefficient. -/
def H1 : Prop :=
  ∀ n k i : ℕ, k ≤ n → i < k → n - i ∣ (choose k i * (k - i)) * choose n k

/-- In the lower range a single prime modulus suffices to detect a carry. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → 2 * k ≤ n → k ^ 2 ≤ 8 * n →
    (log 2 n) ^ 3 ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ n % p < k % p

/-- At large heights the sets of translated positive divisors for distinct
positions in the same row are disjoint. This involves no residue tests. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k i j x y : ℕ, K ≤ k → i < k → j < k →
    x ∣ choose k i * (k - i) → y ∣ choose k j * (k - j) →
    k ^ 2 < (log 2 (x + i)) ^ 3 → x + i = y + j → i = j

theorem weight_dvd_proof : H1 := by
  intro n k i hkn hi
  rw [mul_comm _ (choose n k), ← mul_assoc, Nat.choose_mul hi.le, mul_assoc]
  have he : choose (n - i) (k - i) * (k - i) =
      (n - i) * choose (n - i - 1) (k - i - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - i - 1) (k - i - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n - i),
        Nat.sub_add_cancel (by omega : 1 ≤ k - i)] at h
    exact h.symm
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Each nonsmooth position contributes a large prime. Their product divides
the binomial coefficient since it is coprime to the entire denominator. -/
lemma rough_lower {n k : ℕ} (hkn : k ≤ n) (hd : deficiency n k = 2) :
    k ^ (k - 2) ≤ choose n k := by
  let s := (range k).filter (fun i => n - i ∉ smoothNumbers (k + 1))
  have hcard : s.card = k - 2 := by
    have h := (range k).card_filter_add_card_filter_not
      (fun i => n - i ∈ smoothNumbers (k + 1))
    rw [card_range] at h
    change deficiency n k + s.card = k at h
    omega
  have hex : ∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ k < p := by
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [mem_smoothNumbers'] at h
    push Not at h
    obtain ⟨p, hp, hdvd, hle⟩ := h
    exact ⟨p, hp, hdvd, by omega⟩
  choose! q hprime hdvd hlarge using hex
  have hprod : (∏ i ∈ s, q i) ∣ ∏ i ∈ range k, (n - i) :=
    (Finset.prod_dvd_prod_of_dvd q (fun i => n - i) hdvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  rw [← descFactorial_eq_prod_range, descFactorial_eq_factorial_mul_choose] at hprod
  have hcop : Nat.Coprime (∏ i ∈ s, q i) (k !) := by
    apply Nat.Coprime.prod_left
    intro i hi
    exact (hprime i hi).coprime_factorial_of_lt (hlarge i hi)
  rw [← hcard]
  refine le_trans ?_ (Nat.le_of_dvd (Nat.choose_pos hkn) (hcop.dvd_of_dvd_mul_left hprod))
  apply Finset.pow_card_le_prod
  intro i hi
  exact (hlarge i hi).le

lemma square_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- Use the central binomial coefficient to bound k^k by 4^k k!. -/
lemma quadratic_lower {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n)
    (hd : deficiency n k = 2) : k ^ 2 ≤ 8 * n := by
  have hfac : k ^ k ≤ 4 ^ k * k ! := by
    calc
      k ^ k ≤ (2 * k + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ = choose (2 * k) k * k ! := by rw [descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ 2 ^ (2 * k) * k ! := Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
      _ = 4 ^ k * k ! := by rw [pow_mul]; rfl
  have hbin : k ^ k ≤ 2 ^ k * choose n k := by
    calc
      k ^ k = k ^ 2 * k ^ (k - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ k)]
      _ ≤ _ := Nat.mul_le_mul (square_le_two_pow hk) (rough_lower hkn hd)
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) (Nat.zero_le _)
  calc
    (k ^ 2) ^ k = k ^ k * k ^ k := by rw [sq, mul_pow]
    _ ≤ (4 ^ k * k !) * (2 ^ k * choose n k) := Nat.mul_le_mul hfac hbin
    _ = (4 * 2) ^ k * (k ! * choose n k) := by rw [mul_pow]; ring
    _ ≤ (8 * n) ^ k := by
      rw [← descFactorial_eq_factorial_mul_choose, mul_pow 8 n]
      exact Nat.mul_le_mul_left (8 ^ k) (Nat.descFactorial_le_pow n k)

/-- Only the exponent one term of Kummer's formula is needed here. -/
lemma residue_le {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime)
    (hn : ¬ p ∣ choose n k) : k % p ≤ n % p := by
  have h := Nat.factorization_eq_zero_of_not_dvd hn
  rw [Nat.factorization_choose (b := log p n + 2) hp hkn (by omega),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have h1 := lt_of_not_ge (h (show 1 ∈ Ico 1 (log p n + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩))
  rw [pow_one] at h1
  calc
    k % p ≤ k % p + (n - k) % p := Nat.le_add_right _ _
    _ = (k + (n - k)) % p := by rw [Nat.add_mod k, Nat.mod_eq_of_lt h1]
    _ = n % p := by rw [Nat.add_sub_of_le hkn]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H1 := by
  rintro hrow ⟨A, hsieve⟩ ⟨B, hgap⟩
  apply (Set.finite_Iio (max A B)).subset
  rintro k ⟨n, hk, hd, hc⟩
  change k < max A B
  by_contra! hK
  obtain ⟨ha, hb⟩ := max_le_iff.mp hK
  have hkn : k ≤ n := by omega
  rcases le_or_gt (log 2 n ^ 3) (k ^ 2) with hsmall | hbig
  · have h8 := eight_le hk (by omega : 1 < deficiency n k) hc
    have hlow := quadratic_lower (by omega) hkn hd
    obtain ⟨p, hp, hpk, hlt⟩ := hsieve k n ha hk hlow hsmall
    exact (not_lt_of_ge (residue_le hkn hp (fun h => (not_lt_of_ge hpk) (hc p hp h)))) hlt
  · unfold deficiency at hd
    obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hd
    have atPos : ∀ t ∈ ({i, j} : Finset ℕ), t < k ∧ n - t ∣ (choose k t * (k - t)) := by
      intro t ht
      rw [← he] at ht
      obtain ⟨hr, hs⟩ := mem_filter.mp ht
      have ht' := mem_range.mp hr
      exact ⟨ht', (coprime_smooth hs hc).dvd_of_dvd_mul_right (hrow n k t hkn ht')⟩
    obtain ⟨hi, di⟩ := atPos i (by simp)
    obtain ⟨hj, dj⟩ := atPos j (by simp)
    apply hij
    apply hgap k i j (n - i) (n - j) hb hi hj di dj
    · rwa [Nat.sub_add_cancel (by omega : i ≤ n)]
    · omega

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H1_R1
