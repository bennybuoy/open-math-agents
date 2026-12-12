import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R2_H2_R1

open Finset

/-- Count pairs (k,n) with 1 ≤ k ≤ m and X < n ≤ 2X, X = 2^m.
The sieve removes factors through the cube root of the upper endpoint. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 3 * 2^m < m * (((Icc 1 m) ×ˢ (Ioc (2^m) (2 * 2^m) : Finset ℕ)).filter fun z =>
    (2^z.1 * z.2 + 1).Prime ∧ 2 * 2^m < z.2.minFac ^ 3).card

/-- Upper estimate for the semiprime contribution on all large scales. -/
def H2 : Prop := by
  classical
  exact ∃ M : ℕ, ∀ m : ℕ, M ≤ m → m * ((((Icc 1 m) ×ˢ (Ioc (2^m) (2 * 2^m) : Finset ℕ)).filter fun z =>
    (2^z.1 * z.2 + 1).Prime ∧ 2 * 2^m < z.2.minFac ^ 3).filter fun z => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z.2 = a * b).card ≤ 3 * 2^m

/-- A composite below the cube of its least prime factor is a semiprime. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n < n.minFac ^ 3 → ¬ n.Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b

theorem factorization : H3 := by
  intro n hn hcube hcomp
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  have ha := Nat.minFac_prime (ne_of_gt hn)
  refine ⟨n.minFac, b, ha, ?_, hb⟩
  have bp : 0 < b := by
    by_contra! h
    simp [show b = 0 by omega] at hb
    omega
  have bn : b ≠ 1 := by
    intro e
    rw [e, mul_one] at hb
    exact hcomp (hb.symm ▸ ha : Nat.Prime n)
  by_contra h
  have bd : b ∣ n := ⟨n.minFac, hb.trans (Nat.mul_comm _ _)⟩
  have le := Nat.minFac_le_of_dvd (Nat.minFac_prime bn).two_le
    (dvd_trans (Nat.minFac_dvd b) bd)
  apply (not_le_of_gt hcube)
  calc
    n.minFac ^ 3 = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac * b := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left le 2).trans
      (Nat.minFac_sq_le_self bp h))
    _ = n := hb.symm

theorem main : H1 → H2 → H3 → OMA.R_Erdos1065_erdos_1065_parts_i_R2.H2 := by
  classical
  intro lower upper factors p _
  obtain ⟨M, bound⟩ := upper
  obtain ⟨m, hm, big⟩ := lower (max M p)
  have small := bound m (le_trans (le_max_left _ _) hm)
  let S := (((Icc 1 m) ×ˢ (Ioc (2^m) (2 * 2^m) : Finset ℕ)).filter fun z =>
    (2^z.1 * z.2 + 1).Prime ∧ 2 * 2^m < z.2.minFac ^ 3)
  let T := (S.filter fun z => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z.2 = a * b)
  have ns : ¬ S ⊆ T := by
    intro sub
    exact (not_le_of_gt big) ((Nat.mul_le_mul_left m (card_le_card sub)).trans small)
  obtain ⟨⟨k,n⟩, hz, hout⟩ := Set.not_subset.mp
    (show ¬ (↑(((Icc 1 m) ×ˢ (Ioc (2^m) (2 * 2^m) : Finset ℕ)).filter fun z =>
    (2^z.1 * z.2 + 1).Prime ∧ 2 * 2^m < z.2.minFac ^ 3) : Set (ℕ × ℕ)) ⊆ ↑((((Icc 1 m) ×ˢ (Ioc (2^m) (2 * 2^m) : Finset ℕ)).filter fun z =>
    (2^z.1 * z.2 + 1).Prime ∧ 2 * 2^m < z.2.minFac ^ 3).filter fun z => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z.2 = a * b) from ns)
  have mem : (k,n) ∈ S := hz
  obtain ⟨hr, hp, hc⟩ := mem_filter.mp mem
  have hI : 2^m < n ∧ n ≤ 2 * 2^m := mem_Ioc.mp (mem_product.mp hr).2
  obtain ⟨lo, hi⟩ := hI
  have pl : p ≤ m := le_trans (le_max_right _ _) hm
  have ml : m < 2^m := Nat.lt_two_pow_self
  have prime : n.Prime := by
    by_contra h
    apply hout
    exact mem_filter.mpr ⟨mem, factors n (by omega) (lt_of_le_of_lt hi hc) h⟩
  refine ⟨2^k * n + 1, ⟨n, k, hp, prime, rfl⟩, ?_⟩
  have : n ≤ 2^k * n := Nat.le_mul_of_pos_left n (by positivity)
  omega

end OMA.R_Erdos1065_erdos_1065_parts_i_R2_H2_R1
