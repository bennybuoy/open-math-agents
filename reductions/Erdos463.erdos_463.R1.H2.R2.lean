import OMAReductions.R_Erdos463_erdos_463_R1

namespace OMA.R_Erdos463_erdos_463_R1_H2_R2

/-- Interval form of the elementary Legendre sieve identity. At a prime
stage p, division by p bijects the discarded multiples with the previous
survivors up to the divided endpoint, since earlier primes are coprime to p. -/
def H1 : Prop :=
  ∃ phi : ℕ → ℕ → ℕ, ((∀ x : ℕ, phi 0 x = x) ∧
    (∀ k x : ℕ, phi (k + 1) x =
      if (k + 1).Prime then phi k x - phi k (x / (k + 1)) else phi k x)) ∧
  ∀ a b L : ℕ, 1 ≤ a → a ≤ b →
    phi L b - phi L a =
      ((Finset.Ioc a b).filter (fun m : ℕ => L < m.minFac)).card

/-- A short interval estimate involving only a floor recurrence and prime counts.
The sieve level may vary with the right endpoint. -/
def H2 : Prop :=
  ∀ phi : ℕ → ℕ → ℕ, ((∀ x : ℕ, phi 0 x = x) ∧
    (∀ k x : ℕ, phi (k + 1) x =
      if (k + 1).Prime then phi k x - phi k (x / (k + 1)) else phi k x)) →
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ L : ℕ, K < L ∧
    ((Finset.Ioc (n + K) (n + L)).filter Nat.Prime).card <
      phi L (n + L) - phi L (n + K)

/-- A surplus forces a nonprime survivor. Conversely a witness at distance
d would survive at level d, so choosing the level this way loses no range. -/
theorem main : H1 → H2 → OMA.R_Erdos463_erdos_463_R1.H2 := by
  intro sieve estimate K
  obtain ⟨phi, hrec, identity⟩ := sieve
  obtain ⟨N, hN⟩ := estimate phi hrec K
  refine ⟨N + 1, ?_⟩
  intro n hn
  obtain ⟨L, hL, hcount⟩ := hN n (by omega)
  rw [identity (n + K) (n + L) L (by omega) (by omega)] at hcount
  by_contra h
  apply (not_le_of_gt hcount)
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hi, hfac⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  by_contra hp
  exact h ⟨m, ⟨by omega, hp⟩, hlo, by omega⟩

end OMA.R_Erdos463_erdos_463_R1_H2_R2
