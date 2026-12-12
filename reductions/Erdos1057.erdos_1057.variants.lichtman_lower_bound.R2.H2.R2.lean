import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2

/-- Prime supply with a small threshold for finding a product congruent to one.
The factor (|P|+1)^d allows for the loss from discarding up to d primes. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ (P : Finset ℕ) (L B d t : ℕ), 1 ≤ B ∧ B ^ t ≤ m ∧ d + 2 ≤ t ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ≤ B ∧ p - 1 ∣ L) ∧
      (∀ S : Finset ℕ, S ⊆ P → d < S.card →
        ∃ T : Finset ℕ, T ⊆ S ∧ T.Nonempty ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]) ∧
      (m + 1) ^ 3389 < (P.card.choose t / (P.card + 1) ^ d) ^ 10000

/-- Finite packing lemma. Repeatedly remove disjoint product-one blocks from
each t-set. Their union determines the original set up to a remainder of
size at most d, encodable by a padded length-d word. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (L d t : ℕ), d + 2 ≤ t →
    (∀ S : Finset ℕ, S ⊆ P → d < S.card →
      ∃ T : Finset ℕ, T ⊆ S ∧ T.Nonempty ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]) →
    ∃ F : Finset (Finset ℕ), P.card.choose t / (P.card + 1) ^ d ≤ F.card ∧
      ∀ S ∈ F, S ⊆ P ∧ 2 ≤ S.card ∧ S.card ≤ t ∧ (∏ p ∈ S, p) ≡ 1 [MOD L]

/-- Sufficiency direction of Korselt's criterion for a product of distinct primes. -/
def H3 : Prop :=
  ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, p - 1 ∣ (∏ q ∈ S, q) - 1) → IsCarmichael (∏ p ∈ S, p)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2.H2 := by
  rintro ⟨N, hN⟩ pack korselt
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨P, L, B, d, t, hB, hBt, ht, hp, blocks, hcount⟩ := hN m hm
  obtain ⟨F, hF, good⟩ := pack P L d t ht blocks
  let f := fun S : Finset ℕ => ∏ p ∈ S, p
  have primes : ∀ S ∈ F, ∀ p ∈ S, Nat.Prime p :=
    fun S hS p h => (hp p ((good S hS).1 h)).1
  have recover : ∀ S ∈ F, (f S).primeFactors = S :=
    fun S hS => Nat.primeFactors_prod (primes S hS)
  have inj : Set.InjOn f (↑F : Set (Finset ℕ)) := by
    intro S hS T hT he
    exact (recover S hS).symm.trans ((congrArg Nat.primeFactors he).trans (recover T hT))
  have sub : (↑(F.image f) : Set ℕ) ⊆ {n : ℕ | IsCarmichael n ∧ n ≤ m} := by
    intro n hn
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hs, htwo, hsize, hmod⟩ := good S hS
    constructor
    · apply korselt S htwo (primes S hS)
      intro p h
      have hpos : 1 ≤ f S := Finset.prod_pos (fun q hq => (primes S hS q hq).pos)
      exact dvd_trans (hp p (hs h)).2.2 ((Nat.modEq_iff_dvd' hpos).mp hmod.symm)
    · exact (Finset.prod_le_pow_card S id B (fun p h => (hp p (hs h)).2.1)).trans
        ((Nat.pow_le_pow_right hB hsize).trans hBt)
  have fin : {n : ℕ | IsCarmichael n ∧ n ≤ m}.Finite :=
    (Set.finite_Iic m).subset (fun _ h => h.2)
  have bound := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn inj] at bound
  exact hcount.trans_le (Nat.pow_le_pow_left (hF.trans bound) 10000)

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2
