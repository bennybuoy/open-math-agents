import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3

namespace OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3_H2_R1

private theorem test {p q r : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hq : q = 1 ∨ q.Prime) (hr : r.Prime) (he : p - 1 = 2 * q * r)
    (a : ZMod p) (ha : a ^ (q*r) = -1) (hs : a ^ (2*q) ≠ 1)
    (hl : a ^ (2*r) ≠ 1) : orderOf a = p - 1 := by
  have hq0 : 0 < q := hq.elim (fun h => by omega) Nat.Prime.pos
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hz : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = -1 + 1 := congrArg (fun x : ZMod p => x + 1) h.symm
        _ = 0 := neg_add_cancel _
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  rw [he]
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [mul_assoc, mul_comm, pow_mul, ha]
    simp
  intro d hd hdiv
  rcases hd.dvd_mul.mp hdiv with h | h
  · rcases hd.dvd_mul.mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h, mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), ha]
      exact hn
    · rcases hq with hq | hq
      · exact (hd.not_dvd_one (hq ▸ h)).elim
      rw [(Nat.prime_dvd_prime_iff_eq hd hq).mp h, mul_right_comm,
        Nat.mul_div_cancel _ hq0]
      exact hl
  · rw [(Nat.prime_dvd_prime_iff_eq hd hr).mp h, Nat.mul_div_cancel _ hr.pos]
    exact hs

/- At scale X = N^100, allow (p-1)/2 to be prime or a product q*r.
The two exceptional sets have expected upper bounds of orders N^96
(single generator) and N^(292/3) (three independent generators).
The slack up to N^99 absorbs constants and logarithmic losses. -/

/-- Sieve input with all three bases quadratic nonresidues. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B < N ∧ ∃ S : Finset ℕ, 2 * N^99 < S.card ∧
    ∀ p ∈ S, N < p ∧ p ≤ N^100 ∧ p.Prime ∧
      ∃ q r : ℕ, (q = 1 ∨ q.Prime) ∧ r.Prime ∧ p - 1 = 2 * q * r ∧
        q ≤ N^48 ∧ r ≤ N^73 ∧
        (2 : ZMod p) ^ (q*r) = -1 ∧ (3 : ZMod p) ^ (q*r) = -1 ∧
        (5 : ZMod p) ^ (q*r) = -1

/-- Count prime divisors of the product of a^m - 1 for short exponents. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, C < N → ∃ E : Finset ℕ, E.card ≤ N^99 ∧
    ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m → m ≤ 2 * N^48 →
      ((2 : ZMod p)^m = 1 ∨ (3 : ZMod p)^m = 1 ∨ (5 : ZMod p)^m = 1) → p ∈ E

/-- Rank-three counting bound. A common exponent m forces a collision
among more than m distinct smooth numbers 2^i * 3^j * 5^k modulo p. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, C < N → ∃ E : Finset ℕ, E.card ≤ N^99 ∧
    ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m → m ≤ 2 * N^73 →
      (2 : ZMod p)^m = 1 → (3 : ZMod p)^m = 1 → (5 : ZMod p)^m = 1 → p ∈ E

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3.H2 := by
  intro sieve small triple
  obtain ⟨C, hc⟩ := small
  obtain ⟨D, hd⟩ := triple
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN, S, hS, good⟩ := sieve (B+C+D+5)
  obtain ⟨E, hE, e⟩ := hc N (by omega)
  obtain ⟨F, hF, f⟩ := hd N (by omega)
  have hu := Finset.card_union_le E F
  obtain ⟨p, ps, pu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (E ∪ F).card < S.card by omega)
  obtain ⟨pn, _, pp, q, r, hq, hr, he, sq, sr, a, b, c⟩ := good p ps
  letI : Fact p.Prime := ⟨pp⟩
  have qp : 0 < q := hq.elim (fun h => by omega) Nat.Prime.pos
  have short := mt (e p pp (2*q) (by omega) (by omega))
    (fun h => pu (Finset.mem_union.mpr (.inl h)))
  simp only [not_or] at short
  have t := test (by omega : 5 < p) hq hr he
  refine ⟨p, ⟨pp, ?_, by omega⟩, by omega⟩
  by_cases x : (2 : ZMod p)^(2*r) = 1
  · by_cases y : (3 : ZMod p)^(2*r) = 1
    · refine .inr (.inr (t 5 c short.2.2 ?_))
      intro z
      exact pu (Finset.mem_union.mpr (.inr
        (f p pp (2*r) (by have := hr.pos; omega) (by omega) x y z)))
    · exact .inr (.inl (t 3 b short.2.1 y))
  · exact .inl (t 2 a short.1 x)

end OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3_H2_R1
