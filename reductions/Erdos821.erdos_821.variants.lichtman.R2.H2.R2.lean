import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R2_H2_R2


/-- Supply of shifted smooth primes at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧ ∃ P : Finset ℕ, 2 * t^19 ≤ P.card ∧
    ∀ p ∈ P, p.Prime ∧ t < p ∧ p ≤ t^20 ∧ (∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ t^2)

/-- Take products of k distinct primes. The binomial coefficient is at least
d^k since each numerator factor is at least d*k and k! ≤ k^k. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (l x y k d : ℕ), 0 < k → 0 < d → 2 * (d * k) ≤ P.card →
    (∀ p ∈ P, p.Prime ∧ l < p ∧ p ≤ x ∧ (∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ y)) →
    ∃ S : Finset ℕ, d^k ≤ S.card ∧
      ∀ m ∈ S, l ≤ m.totient ∧ m.totient ≤ x^k ∧ (∀ q : ℕ, q.Prime → q ∣ m.totient → q ≤ y)

/-- Count smooth integers by their exponent vectors on primes up to t².
Each coordinate has O(t³ log t) choices. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, B < t → ∀ T : Finset ℕ,
    (∀ n ∈ T, 0 < n ∧ n ≤ (t^20)^(t^3) ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ t^2)) →
    T.card ≤ t^(t^3)

lemma finiteFiber (n : ℕ) (hn : 0 < n) :
    {m : ℕ | m.totient = n}.Finite := by
  apply (Set.finite_Iic (n * ∏ p ∈ Finset.Icc 1 (n+1), p)).subset
  intro m hm
  change m.totient = n at hm
  have hs : m.primeFactors ⊆ Finset.Icc 1 (n+1) := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have he := Nat.totient_dvd_of_dvd hd
    rw [hm, Nat.totient_prime h] at he
    have := Nat.le_of_dvd hn he
    exact Finset.mem_Icc.mpr ⟨h.pos, by omega⟩
  have he := Nat.totient_mul_prod_primeFactors m
  rw [hm] at he
  apply Nat.le_of_dvd (Nat.mul_pos hn (Finset.prod_pos fun p hp =>
    (Finset.mem_Icc.mp hp).1))
  exact dvd_trans (show m ∣ n * ∏ p ∈ m.primeFactors, p by rw [he]; exact dvd_mul_right _ _)
    (mul_dvd_mul_left n (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs))

theorem main : H1 → H2 → H3 → OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H2 := by
  rintro h1 h2 ⟨B, h3⟩
  refine ⟨8, 11, by decide, by decide, Set.infinite_of_forall_exists_gt ?_⟩
  intro N
  obtain ⟨t, ht, P, hp, hP⟩ := h1 (B + N + 1)
  have ht1 : 1 < t := by omega
  let k := t^3
  have hk : 0 < k := by unfold k; positivity
  have hc : 2 * (t^16 * k) ≤ P.card := by
    unfold k
    rw [← pow_add]
    exact hp
  obtain ⟨S, hs, hS⟩ := h2 P t (t^20) (t^2) k (t^16) hk (by positivity) hc hP
  have hi := h3 t (by omega) (S.image Nat.totient) (by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨lt_of_lt_of_le (by omega : 0 < t) (hS m hm).1, (hS m hm).2⟩)
  let u := t^k
  have hu : 1 < u := one_lt_pow₀ ht1 hk.ne'
  have hc' : (S.image Nat.totient).card * u^15 ≤ S.card := by
    apply le_trans (Nat.mul_le_mul_right _ hi)
    change u * u^15 ≤ _
    rw [← pow_succ', show u^16 = (t^16)^k by unfold u; rw [← pow_mul, mul_comm, pow_mul]]
    exact hs
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hs)
  obtain ⟨n, hn, hf⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := Nat.totient) (fun m hm => Finset.mem_image_of_mem _ hm) (hne.image _) hc'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hl, hx, _⟩ := hS m hm
  have hg : u^15 ≤ Erdos821.g m.totient := by
    apply hf.trans
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun a ha => (Finset.mem_filter.mp ha).2)
      (finiteFiber _ (by omega))
  refine ⟨m.totient, ?_, by omega⟩
  change m.totient^8 < Erdos821.g m.totient ^ 11
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hx _) (by
    unfold u at hg
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hg 11)
    simp only [← pow_mul]
    unfold k
    apply pow_lt_pow_right₀ ht1
    omega)

end OMA.R_Erdos821_erdos_821_variants_lichtman_R2_H2_R2
