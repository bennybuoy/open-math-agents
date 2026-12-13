import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1

namespace OMA.R_Erdos396_erdos_396_R8_H2_R1_H2_R2

open Finset

/-- A one-variable digit sieve. For fixed M one can discard the progression
and count up to M*T. In each full block of p^r cofactors only ((p+1)/2)^r
survive. Group primes by the number of full digits available. -/
def H1 : Prop :=
  let defects (x : ℕ) : Finset ℕ :=
    x.primeFactors.filter fun (p : ℕ) =>
      ((Icc 1 x).filter fun j => p ^ j ≤ 2 * ((x / p) % p ^ j)) = ∅
  let small (M i d T : ℕ) : Finset ℕ :=
    (range T).filter fun (t : ℕ) =>
      ((defects (M * (t + 1) - 1 - i)).filter fun p => p ^ d ≤ T).Nonempty
  ∀ M i A : ℕ, i + 2 ≤ M → ∃ D : ℕ, ∀ d ≥ D, ∃ N : ℕ, ∀ T ≥ N,
    A * (small M i d T).card ≤ T

/-- Lower sieve estimate using only positive-order binomial moments.
The truncation may depend on the cutoff exponent, but the density must
be uniform as the cutoff decreases. -/
def H2 : Prop :=
  let modulus (k B : ℕ) : ℕ :=
    ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  let defects (x : ℕ) : Finset ℕ :=
    x.primeFactors.filter fun (p : ℕ) =>
      ((Icc 1 x).filter fun j => p ^ j ≤ 2 * ((x / p) % p ^ j)) = ∅
  let large (M k d T t : ℕ) : Finset ℕ :=
    ((range (k + 1)).biUnion fun i => defects (M * (t + 1) - 1 - i)).filter
      fun p => T < p ^ d
  ∀ k : ℕ, ∃ B C : ℕ, 2 * k + 2 ≤ B ∧ 0 < C ∧ 4 * C * (k + 1) ≤ B ∧
    ∀ D : ℕ, ∃ d ≥ D, ∃ r : ℕ, ∀ N : ℕ, ∃ T ≥ N,
      (T : ℤ) ≤ (C : ℤ) * (∑ j ∈ range (2 * r + 2),
        (-1 : ℤ) ^ j * ∑ t ∈ range T,
          (((large (modulus k B) k d T t).card.choose j : ℕ) : ℤ))

lemma sieve (T r : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (2*r+2), (-1 : ℤ)^j * ∑ t ∈ range T, ((f t).choose j : ℤ)) ≤
      (((range T).filter fun (t : ℕ) => f t = 0).card : ℤ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro t _
  cases h : f t with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    simp
  | succ n =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_add, pow_mul]

lemma detect {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hd : p ∣ x)
    (hn : ¬ p ∣ Nat.centralBinom (x / p)) :
    p ∈ (x.primeFactors.filter fun (p : ℕ) =>
    ((Icc 1 x).filter fun j => p ^ j ≤ 2 * ((x / p) % p ^ j)) = ∅) := by
  rw [Finset.mem_filter]
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hx⟩, ?_⟩
  rw [Finset.filter_eq_empty_iff]
  intro j hj h
  apply hn
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := Nat.log p (x / p + x / p) + j + 1) hp (by omega)]
  apply ne_of_gt
  apply card_pos.mpr
  exact ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp hj).1, by omega⟩, by rwa [← two_mul]⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R8_H2_R1.H2 := by
  intro hs hl k
  let modulus (k B : ℕ) : ℕ :=
    ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  let defects (x : ℕ) : Finset ℕ :=
    x.primeFactors.filter fun (p : ℕ) =>
      ((Icc 1 x).filter fun j => p ^ j ≤ 2 * ((x / p) % p ^ j)) = ∅
  let small (M i d T : ℕ) : Finset ℕ :=
    (range T).filter fun (t : ℕ) =>
      ((defects (M * (t + 1) - 1 - i)).filter fun p => p ^ d ≤ T).Nonempty
  let large (M k d T t : ℕ) : Finset ℕ :=
    ((range (k + 1)).biUnion fun i => defects (M * (t + 1) - 1 - i)).filter
      fun p => T < p ^ d

  obtain ⟨B,C,hB,hC,hBC,hL⟩ := hl k
  let M := modulus k B
  let A := 4*C*(k+1)
  have hm : k + 2 ≤ M :=
    OMA.R_Erdos396_erdos_396_R8_H2_R1.primorial_pow_ge_succ_succ hB
  have hu : ∀ i : ℕ, ∃ D : ℕ, ∀ d ≥ D, ∃ N : ℕ, ∀ T ≥ N,
      A * (small M (min i k) d T).card ≤ T :=
    fun i => hs M _ A (by omega)
  choose D hD using hu
  let I := range (k+1)
  obtain ⟨d,hd,r,hr⟩ := hL (I.sup D)
  have hu' : ∀ i : ℕ, ∃ N : ℕ, ∀ T ≥ N, i ∈ I → A * (small M i d T).card ≤ T := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨N,hN⟩ := hD i d ((le_sup hi).trans hd)
      rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))] at hN
      exact ⟨N, fun T ht _ => hN T ht⟩
    · exact ⟨0, fun _ _ h => (hi h).elim⟩
  choose N hN using hu'
  obtain ⟨T,hT,ht⟩ := hr (I.sup N + A^2*M + A + 1)
  let U := I.biUnion fun i => small M i d T
  have huT : 4*C*U.card ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    rw [mul_right_comm]
    change A * U.card ≤ T * (k+1)
    calc
      _ ≤ A * ∑ i ∈ I, (small M i d T).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, A * (small M i d T).card := by rw [mul_sum]
      _ ≤ ∑ _i ∈ I, T := sum_le_sum fun i hi => hN i T (by
        have : N i ≤ I.sup N := le_sup hi
        omega) hi
      _ = _ := by simp [I, mul_comm]
  let f := fun t => (large M k d T t).card
  let S := (range T).filter fun (t : ℕ) => f t = 0
  have hS : T ≤ C * S.card := by
    have h := ht.trans (mul_le_mul_of_nonneg_left (sieve T r f) (by positivity))
    exact_mod_cast h
  have ha : 0 < A := by unfold A; positivity
  have hb : A * (T / B) ≤ T :=
    (Nat.mul_le_mul_right _ hBC).trans (Nat.mul_div_le _ _)
  have hq : A * Nat.sqrt (M*T) ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq T, sq (Nat.sqrt (M*T))]
    calc
      _ ≤ A^2 * (M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ ≤ T * T := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨B,hB,T,S \ U, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · have hc : S.card ≤ (S \ U).card + U.card := card_le_card_sdiff_add_card
    have hc' := Nat.mul_le_mul_left (4*C) hc
    rw [mul_add, mul_assoc 4 C S.card] at hc'
    apply Nat.lt_of_mul_lt_mul_left (a := 4*C)
    rw [← mul_assoc, mul_add, mul_add]
    change A * (T / B) + A * Nat.sqrt (M*T) + A * 1 < _
    omega
  · intro t ht' p hp _ n i hi hdv
    obtain ⟨hs',hu'⟩ := mem_sdiff.mp ht'
    obtain ⟨htT,hf⟩ := mem_filter.mp hs'
    have hi' : i ∈ I := mem_range.mpr (by omega)
    have hn : n - i ≠ 0 := by
      change M * (t+1) - 1 - i ≠ 0
      rw [Nat.mul_succ]
      omega
    by_contra h
    have he := detect hn hp hdv h
    rcases le_or_gt (p^d) T with hle | hgt
    · apply hu'
      refine mem_biUnion.mpr ⟨i,hi',?_⟩
      unfold small
      rw [mem_filter]
      exact ⟨htT,p,mem_filter.mpr ⟨he,hle⟩⟩
    · have hmem : p ∈ large M k d T t :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi',he⟩,hgt⟩
      exact (ne_of_gt (card_pos.mpr ⟨p,hmem⟩)) hf

end OMA.R_Erdos396_erdos_396_R8_H2_R1_H2_R2
