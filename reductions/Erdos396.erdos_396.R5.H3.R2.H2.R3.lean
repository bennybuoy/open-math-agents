import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R3

open Finset
open scoped Classical

private lemma convert_carry {m p j : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hj : 1 ≤ j) (hc : p ^ (j + 1) ≤ 2 * (m % p ^ (j + 1))) :
    ∃ s ∈ Icc 1 (Nat.log p (2 * (m / p))), p ^ s ≤ 2 * ((m / p) % p ^ s) := by
  obtain ⟨q, rfl⟩ := hd
  rw [pow_succ', Nat.mul_mod_mul_left, mul_left_comm 2] at hc
  have h := Nat.le_of_mul_le_mul_left hc hp.pos
  rw [Nat.mul_div_cancel_left _ hp.pos]
  exact ⟨j, mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le hp.one_lt
    (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))⟩, h⟩

/-- Numerical tail estimate. Group primes by s = floor(log_p T) and
take R = s - 1. The rounding costs at most a factor two, leaving
a geometrically weighted sum of reciprocal primes on each band. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ L ≥ 2, ∃ N : ℕ, ∀ T ≥ N, ∃ R : ℕ → ℕ,
    A * (∑ p ∈ (range (T + 1)).filter (fun p => Nat.Prime p ∧ p ^ L ≤ T),
      (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) ≤ T

/-- One progression modulo a prime power. The units digit is zero
and each of the next r digits has at most ceil(p/2) choices. -/
def H2 : Prop :=
  ∀ M a T p r : ℕ, a ≤ M → p.Prime → ¬ p ∣ M →
    ((range T).filter fun t =>
      p ∣ M * (t + 1) - a ∧ ∀ j ∈ Icc 1 r, 2 * ((M * (t + 1) - a) % p ^ (j + 1)) < p ^ (j + 1)).card ≤
        (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r

/-- Only primes above a fixed power of T remain. The density margin
must be uniform in L, but the starting scale may depend on L.
Each shifted factor O(T) has only boundedly many such primes. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ 0 < D ∧
    ∀ L ≥ 2, ∀ N : ℕ, ∃ T ≥ N, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B) + 2 * (T / D) < G.card ∧
      ∀ t ∈ G, ∀ i ∈ range (k + 1),
        let m := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - (i + 1)
        ∀ p ∈ m.primeFactors, T < p ^ L →
          ∃ j ∈ Icc 1 L, p ^ (j + 1) ≤ 2 * (m % p ^ (j + 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R5_H3_R2.H2 := by
  intro tail box large k
  obtain ⟨B, D, hB, hk, hD, runs⟩ := large k
  refine ⟨B, B, D, hB, hk, le_rfl, hD, ?_⟩
  intro N
  obtain ⟨L, hL, N₀, cost⟩ := tail (D * (k + 1))
  obtain ⟨T, hT, G, hG, hcard, good⟩ := runs L hL (max N N₀)
  obtain ⟨R, budget⟩ := cost T (le_trans (le_max_right _ _) hT)
  let M := B.factorial ^ ((k + 1) ^ 2)
  have hM : k + 1 < M := (OMA.R_Erdos396_erdos_396_R5.small_primes k B hB).1
  let P := (range (T + 1)).filter (fun p => Nat.Prime p ∧ p ^ L ≤ T)
  let Q := P.filter (fun p => B < p)
  let w := fun p : ℕ => (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p
  let bad := fun i p : ℕ => (range T).filter fun t =>
    p ∣ M * (t + 1) - (i + 1) ∧ ∀ j ∈ Icc 1 (R p), 2 * ((M * (t + 1) - (i + 1)) % p ^ (j + 1)) < p ^ (j + 1)
  let E := (range (k + 1)).biUnion fun i => Q.biUnion (bad i)
  have loss : E.card ≤ T / D := by
    apply Nat.le_div_iff_mul_le hD |>.mpr
    calc
      E.card * D ≤ (∑ i ∈ range (k + 1), ∑ p ∈ Q, w p) * D := by
        apply Nat.mul_le_mul_right
        refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
        refine card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
        obtain ⟨hpP, hbp⟩ := mem_filter.mp hp
        have prime := (mem_filter.mp hpP).2.1
        have hi' := mem_range.mp hi
        apply box M (i + 1) T p (R p) (by omega) prime
        intro hd
        exact (Nat.not_le.mpr hbp) ((prime.dvd_factorial).mp (prime.dvd_of_dvd_pow hd))
      _ ≤ ((k + 1) * ∑ p ∈ P, w p) * D := by
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (sum_le_sum_of_subset (filter_subset _ _)))
      _ ≤ T := by
        rw [Nat.mul_comm _ D, ← Nat.mul_assoc]
        exact budget
  refine ⟨T, le_trans (le_max_left _ _) hT, lt_of_lt_of_le
    (b := (G \ E).card) ?_ (card_le_card ?_)⟩
  · have : G.card ≤ (G \ E).card + E.card := card_le_card_sdiff_add_card
    omega
  intro t ht
  obtain ⟨htG, htE⟩ := mem_sdiff.mp ht
  refine mem_filter.mpr ⟨hG htG, ?_⟩
  dsimp only
  intro i hi
  rw [Nat.sub_sub, Nat.add_comm 1 i]
  intro p hp hbp
  obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases hs : p ^ L ≤ T
  · have hpQ : p ∈ Q := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow (by omega : L ≠ 0) p).trans hs)),
        prime, hs⟩, hbp⟩
    by_contra hn
    apply htE
    refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨p, hpQ, ?_⟩⟩
    simp only [bad, mem_filter]
    refine ⟨hG htG, hd, ?_⟩
    intro j hj
    exact lt_of_not_ge fun hc => hn (convert_carry prime hd (mem_Icc.mp hj).1 hc)
  · obtain ⟨j, hj, hc⟩ := good t htG i hi p hp (lt_of_not_ge hs)
    exact convert_carry prime hd (mem_Icc.mp hj).1 hc

end OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R3
