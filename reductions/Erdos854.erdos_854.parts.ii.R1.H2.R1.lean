import OMAReductions.R_Erdos854_erdos_854_parts_ii_R1

namespace OMA.R_Erdos854_erdos_854_parts_ii_R1_H2_R1

open Filter Erdos854

/-- Translate the interior of a gap to the origin. For each prime divisor
of m use the negative of the left endpoint modulo that prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ∀ g ∈ gapSet m, ∃ r : ℕ → ℕ,
    ∀ x : ℕ, 0 < x → x < g → ∃ p ∈ m.primeFactors, x ≡ r p [MOD p]

/-- Realize an endpoint-avoiding cover by CRT. A gap longer than two
cannot cross a period boundary since both neighbours of m are units. -/
def H2 : Prop :=
  ∀ m t : ℕ, 1 < m → 2 < t → ∀ s : ℕ → ℕ,
    (∀ p ∈ m.primeFactors, ¬ (0 ≡ s p [MOD p]) ∧ ¬ (t ≡ s p [MOD p])) →
    (∀ x : ℕ, 0 < x → x < t → ∃ p ∈ m.primeFactors, x ≡ s p [MOD p]) →
    t ∈ gapSet m

/-- Sufficient covering conjecture. Given a cover of an open interval,
each full block of B lengths up to g / B admits a cover missing both ends.
The residue choices may change completely between blocks. -/
def H3 : Prop :=
  ∃ B : ℕ, 3 < B ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (g : ℕ) (r : ℕ → ℕ),
    (∀ x : ℕ, 0 < x → x < g → ∃ p ∈ (kthPrimorial k).primeFactors, x ≡ r p [MOD p]) →
    ∀ i : ℕ, B * B * (i + 1) ≤ g →
    ∃ t : ℕ, 2 < t ∧ B * i ≤ t ∧ t < B * (i + 1) ∧ ∃ s : ℕ → ℕ,
      (∀ p ∈ (kthPrimorial k).primeFactors, ¬ (0 ≡ s p [MOD p]) ∧ ¬ (t ≡ s p [MOD p])) ∧
      (∀ x : ℕ, 0 < x → x < t → ∃ p ∈ (kthPrimorial k).primeFactors, x ≡ s p [MOD p])

theorem main : H1 → H2 → H3 → OMA.R_Erdos854_erdos_854_parts_ii_R1.H2 := by
  rintro hcover hgap ⟨B, hB, hblocks⟩
  refine ⟨B * B, Nat.mul_pos (by omega) (by omega), ?_⟩
  filter_upwards [hblocks, eventually_ge_atTop 1] with k hk hk1
  have hm : 1 < kthPrimorial k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [kthPrimorial, Finset.prod_range_succ]
    have hp : 0 < ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i :=
      Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    exact lt_of_lt_of_le (Nat.prime_nth_prime j).one_lt (Nat.le_mul_of_pos_left _ hp)
  intro g hg
  obtain ⟨r, hr⟩ := hcover _ hm g hg
  let S := gapSet (kthPrimorial k)
  by_contra! h
  change B * B * S.card < g at h
  -- Each full block contributes a distinct gap strictly below g.
  have sub : Finset.range S.card ⊆ (S.erase g).image (fun t => t / B) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hbound := (Nat.mul_le_mul_left (B * B) (show i + 1 ≤ S.card from hi')).trans h.le
    obtain ⟨t, ht, hlo, hhi, s, hs, hx⟩ := hk g r hr i hbound
    refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr
      ⟨(hhi.trans_le ((Nat.mul_le_mul_right (i + 1) (Nat.le_mul_of_pos_left B (by omega : 0 < B))).trans hbound)).ne, hgap _ _ hm ht s hs hx⟩, ?_⟩
    rw [Nat.mul_comm] at hlo hhi
    exact Nat.div_eq_of_lt_le hlo hhi
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_erase_of_mem (show g ∈ S from hg)] at hc
  have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨g, hg⟩)
  omega

end OMA.R_Erdos854_erdos_854_parts_ii_R1_H2_R1
