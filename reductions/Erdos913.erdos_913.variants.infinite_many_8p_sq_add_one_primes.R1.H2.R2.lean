import OMAReductions.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1

/-!
Sieve a dyadic interval only to the cube root of the largest quadratic
value. The remaining values have at most two prime factors counted with
multiplicity. A negative Liouville sum on such intervals suffices.
-/

namespace OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R2

def H1 : Prop :=
  ∀ (t : ℕ) (l : List ℕ), (∀ q ∈ l, t < q) → (t + 1) ^ l.length ≤ l.prod

def H2 : Prop :=
  ∀ N : ℕ, ∃ X t : ℕ, N ≤ X ∧ 32 * X ^ 2 ≤ t ^ 3 ∧ (t - 1) ^ 3 < 32 * X ^ 2 ∧
    (∑ p ∈ (Finset.Icc X (2 * X)).filter (fun p : ℕ =>
      p.Prime ∧ t < (8 * p ^ 2 - 1).minFac),
      (-1 : ℤ) ^ (8 * p ^ 2 - 1).primeFactorsList.length) < 0

section Proof

theorem product_bound : H1 := by
  intro t l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma negative_term {s : Finset ℕ} {f : ℕ → ℤ} (h : (∑ i ∈ s, f i) < 0) :
    ∃ i ∈ s, f i < 0 := by
  by_contra! hn
  exact (not_le_of_gt h) (Finset.sum_nonneg hn)

theorem main : H1 → H2 →
    OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1.H2 := by
  intro hprod hsum N
  obtain ⟨X, t, hX, ht, _, hs⟩ := hsum N
  obtain ⟨p, hp, hsign⟩ := negative_term hs
  obtain ⟨hI, hp, hm⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hI
  let n := 8 * p ^ 2 - 1
  change (-1 : ℤ) ^ n.primeFactorsList.length < 0 at hsign
  have hlarge : 3 * p < n := by
    dsimp [n]
    have := hp.two_le
    have : 3 * p + 1 < 8 * p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hn : n ≠ 0 := by omega
  have hsmall : n < t ^ 3 := by
    have hsq := Nat.pow_le_pow_left hu 2
    dsimp [n]
    have : 8 * p ^ 2 ≤ t ^ 3 := by nlinarith only [hsq, ht]
    have := hp.two_le
    omega
  have hb := hprod t n.primeFactorsList (fun q hq =>
    lt_of_lt_of_le hm (Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq)))
  rw [Nat.prod_primeFactorsList hn] at hb
  have hlen : n.primeFactorsList.length < 3 := by
    by_contra! he
    exact (not_le_of_gt hsmall) ((Nat.pow_le_pow_left (Nat.le_succ t) 3).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos t) he).trans hb))
  have hprime : n.Prime := by
    have heq := Nat.prod_primeFactorsList hn
    have hall : ∀ q ∈ n.primeFactorsList, Nat.Prime q :=
      fun _ hq => Nat.prime_of_mem_primeFactorsList hq
    generalize n.primeFactorsList = l at hlen hsign heq hall
    match l with
    | [] => norm_num at hsign
    | [a] =>
      simp at heq
      exact heq ▸ hall a (by simp)
    | [_, _] => norm_num at hsign
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
  refine ⟨3 * p, Nat.mul_le_mul_left 3 (Nat.sInf_le ?_)⟩
  refine ⟨hX.trans hl, hp, ?_⟩
  intro q hq hqp hd
  have he := (Nat.dvd_prime hprime).mp hd
  exact he.elim hqp.ne_one (fun e => (not_le_of_gt hlarge) (e ▸ hq))

end Proof

end OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R2
