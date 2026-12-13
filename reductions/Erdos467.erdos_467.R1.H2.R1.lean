import OMAReductions.R_Erdos467_erdos_467_R1

/-!
# Sparse intervals for the split-prime sieve

Sample a progression of step K! starting at 1 modulo K! inside a sparse
interval. Every split prime dividing the step disappears automatically.
Each remaining split prime hits at most one residue of the sample indices.
The entire upper half of the primes remains available for repairs.
-/

namespace OMA.R_Erdos467_erdos_467_R1_H2_R1

open Erdos467 Filter

/-- A weakened gap problem for the split primorial. For each fixed stretch
factor allow a small exceptional set, independent in size of the stretch. -/
def H1 : Prop :=
  ∀ A : ℕ, 0 < A → ∀ᶠ x : ℕ in atTop, ∃ a : ℕ,
    8 * ((Finset.range (A * x)).filter fun i =>
      ∀ p ∈ primesUpTo (x / 2), p % 3 = 1 → ¬ p ∣ a + i).card ≤
      (primesUpTo x).card

/-- A dyadic prime count with slack, following from the ordinary PNT. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop, (primesUpTo x).card ≤
    4 * ((primesUpTo x).filter fun p => x / 2 < p).card

theorem main : H1 → H2 → OMA.R_Erdos467_erdos_467_R1.H2 := by
  intro hg hp
  refine ⟨2, 2, le_rfl, by decide, ?_⟩
  intro K
  let M := Nat.factorial K
  have hm : 0 < M := Nat.factorial_pos _
  filter_upwards [hg (M + 2) (by omega), hp, eventually_ge_atTop (2 * K + 8)]
    with x hx hcount hxK
  obtain ⟨a, ha⟩ := hx
  let r := M - a % M + 1
  let f := fun n : ℕ => M * n + r
  have hform (n : ℕ) : a + f n = M * (a / M + 1 + n) + 1 := by
    have := Nat.mod_add_div a M
    have := Nat.mod_lt a hm
    unfold f r
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  let B := (primesUpTo (x / 2)).filter fun p => p % 3 = 1 ∧ ¬ p ∣ M
  have hb (p : ℕ) (h : p ∈ B) : p.Prime ∧ K < p ∧ p ≤ x / 2 := by
    obtain ⟨h₀, _, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp h₀
    exact ⟨hpr, lt_of_not_ge fun hle => hd (Nat.dvd_factorial hpr.pos hle),
      (Finset.mem_Icc.mp hi).2⟩
  have pick (p : ℕ) : ∃ b : ℕ, (∃ n : ℕ, p ∣ a + f n) → p ∣ a + f b := by
    by_cases h : ∃ n : ℕ, p ∣ a + f n
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨0, fun e => (h e).elim⟩
  choose b hchoice using pick
  let E := (Finset.range x).filter fun n => ∀ p ∈ B, n % p ≠ b p % p
  have he : 8 * E.card ≤ (primesUpTo x).card := by
    apply le_trans _ ha
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card_of_injOn f
    · intro n hn
      obtain ⟨hnx, havoid⟩ := Finset.mem_filter.mp hn
      have hlt := Nat.mul_le_mul_left M (Finset.mem_range.mp hnx)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · unfold f r
        rw [Nat.add_mul]
        rw [Nat.mul_succ] at hlt
        omega
      intro p hsmall hmod hd
      have hpr := (Finset.mem_filter.mp hsmall).2
      have hnd : ¬ p ∣ M := by
        intro hdiv
        rw [hform] at hd
        exact hpr.not_dvd_one ((Nat.dvd_add_iff_right
          (dvd_mul_of_dvd_left hdiv _)).mpr hd)
      apply havoid p (Finset.mem_filter.mpr ⟨hsmall, hmod, hnd⟩)
      have heq := (Nat.modEq_zero_iff_dvd.mpr hd).trans
        (Nat.modEq_zero_iff_dvd.mpr (hchoice p ⟨n, hd⟩)).symm
      exact Nat.ModEq.cancel_left_of_coprime (hpr.coprime_iff_not_dvd.mpr hnd)
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl r) (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) heq))
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  let T := (primesUpTo x).filter fun p => p % 3 = 2 ∧ x / 2 < p
  let D := (primesUpTo x).filter fun p => K < p ∧ p % 3 = 1
  have hBD : B ⊆ D := by
    intro p h
    obtain ⟨hpr, hk, hu⟩ := hb p h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, by omega⟩, hpr⟩, hk, (Finset.mem_filter.mp h).2.1⟩
  have hsize : E.card ≤ (D \ B).card + T.card / 2 := by
    have hs : ((primesUpTo x).filter fun p => x / 2 < p) ⊆ (D \ B) ∪ T := by
      intro p h
      obtain ⟨hpx, hu⟩ := Finset.mem_filter.mp h
      by_cases h2 : p % 3 = 2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpx, h2, hu⟩)
      have h3 : ¬ 3 ∣ p := fun hd =>
        absurd (((Finset.mem_filter.mp hpx).2.eq_one_or_self_of_dvd 3 hd)) (by omega)
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hpx, by omega⟩, fun h' => (not_lt.mpr (hb p h').2.2) hu⟩)
    have := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨U, hu, huc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self T.card 2)
  have hdt : Disjoint D T := by
    apply Finset.disjoint_left.mpr
    intro p hd ht
    have := (Finset.mem_filter.mp hd).2.2
    have := (Finset.mem_filter.mp ht).2.1
    omega
  have hdu := hdt.mono_right hu
  have hcard : E.card ≤ ((D \ B) ∪ U).card := by
    rw [Finset.card_union_of_disjoint (hdu.mono_left Finset.sdiff_subset), huc]
    exact hsize
  obtain ⟨c, hc⟩ := OMA.R_Erdos467_erdos_467_R1.patch (x := x) b
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdu.mono_left hBD⟩)
    hcard (by
      intro n hn hnE
      by_contra! h
      exact hnE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, h⟩))
  let S := B ∪ ((D \ B) ∪ U)
  refine ⟨S, c, Finset.union_subset (hBD.trans Finset.subset_union_left)
    (Finset.union_subset_union Finset.sdiff_subset hu), ?_⟩
  have hz : ((Finset.range x).filter fun n => ∀ p ∈ S, n % p ≠ c p % p) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hi, hav⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hps, heq⟩ := hc n (Finset.mem_range.mp hi)
    exact hav p hps heq
  have hsub : T \ U ⊆ T \ S := by
    intro p h
    obtain ⟨ht, hnu⟩ := Finset.mem_sdiff.mp h
    have hnd := Finset.disjoint_right.mp hdt ht
    refine Finset.mem_sdiff.mpr ⟨ht, ?_⟩
    intro hs
    rcases Finset.mem_union.mp hs with h | h
    · exact hnd (hBD h)
    rcases Finset.mem_union.mp h with h | h
    · exact hnd (Finset.mem_sdiff.mp h).1
    exact hnu h
  change T.card / 2 + _ ≤ (T \ S).card
  rw [hz, Finset.card_empty]
  apply le_trans _ (Finset.card_le_card hsub)
  rw [Finset.card_sdiff_of_subset hu, huc]
  omega

end OMA.R_Erdos467_erdos_467_R1_H2_R1
