import OMAReductions.R_Erdos688_erdos_688_parts_ii_R1

namespace OMA.R_Erdos688_erdos_688_parts_ii_R1_H2_R1

open Finset

/-- A dyadic prime count with slack in the prime number theorem constant. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    ((Ioc (n / 2) n).filter Nat.Prime).card ≤ n / Nat.log 2 n

/-- A uniform lower bound for the number of integers in a translated interval
coprime to the product of the sieving primes up to half its length. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ,
    2 * (n / Nat.log 2 n) <
      ((Icc 1 n).filter fun m =>
        Nat.Coprime (∏ p ∈ (Icc 2 (n / 2)).filter
          (fun p => p.Prime ∧ n < p ^ k), p) (t + m)).card

theorem main : H1 → H2 → OMA.R_Erdos688_erdos_688_parts_ii_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂ k hk
  refine ⟨max A B, ?_⟩
  intro n hn a
  let S := (Icc 2 (n / 2)).filter (fun p => p.Prime ∧ n < p ^ k)
  have prime : ∀ p ∈ S, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2.1
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset (fun p => p - a p % p)
    (fun p => p) S (fun p hp => (prime p hp).ne_zero) (by
      intro p hp q hq hne
      exact (prime p hp).coprime_iff_not_dvd.mpr fun hd =>
        ((Nat.dvd_prime (prime q hq)).mp hd).elim (prime p hp).ne_one hne)
  let T := (Ioc (n / 2) n).filter Nat.Prime
  let F := fun p : ℕ => ({a p % p, a p % p + p} : Finset ℕ)
  have bound : (T.biUnion F).card ≤ 2 * (n / Nat.log 2 n) := by
    calc
      _ ≤ ∑ p ∈ T, (F p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ T, 2 := sum_le_sum fun _ _ => card_le_two
      _ = 2 * T.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 (hA n (le_of_max_le_left hn))
  obtain ⟨m, hm, hout⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt bound (hB n (le_of_max_le_right hn) t))
  obtain ⟨hmn, hc⟩ := mem_filter.mp hm
  obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hmn
  refine ⟨m, hm₁, hm₂, ?_⟩
  intro p hp hpow hpn he
  by_cases h : p ≤ n / 2
  · have hs : p ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, h⟩, hp, hpow⟩
    apply hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hc p hs)
    apply Nat.modEq_zero_iff_dvd.mp
    have ha : a p % p ≡ m [MOD p] := (Nat.mod_modEq _ _).trans he
    have hz := (ht p hs).add ha.symm
    rw [Nat.sub_add_cancel (Nat.mod_lt (a p) hp.pos).le] at hz
    exact hz.trans (dvd_refl p).modEq_zero_nat
  · apply hout
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge h, hpn⟩, hp⟩, ?_⟩
    have hd : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have eq := Nat.mod_add_div m p
    change a p % p = m % p at he
    simp only [F, mem_insert, mem_singleton, he]
    have casesQ : ∀ q : ℕ, q < 2 → q = 0 ∨ q = 1 := by
      intro q hq
      interval_cases q <;> simp
    rcases casesQ _ hd with hq | hq
    · left
      simpa [hq] using eq.symm
    · right
      simpa [hq] using eq.symm

end OMA.R_Erdos688_erdos_688_parts_ii_R1_H2_R1
