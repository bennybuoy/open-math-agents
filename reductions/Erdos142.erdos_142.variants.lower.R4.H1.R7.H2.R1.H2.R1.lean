import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1

/-! A translate cover of an extremal set induces a coloring. A monochromatic
progression pulls back to a progression in one translate of that set. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1

open Erdos142 Filter Real

/-- A quantitative van der Waerden bound. The largest color class and the
quantitative density theorem of OpenAI, Quasipolynomial Bounds for Arithmetic
Progressions, give this estimate for each fixed length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
    (q : ℝ) < (log (N : ℝ)) ^ 3 → ∀ f : ℕ → Fin q,
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a

/-- Translates of any nonempty S cover the interval at logarithmic cost.
Choose shifts independently from the 2N-1 possible differences. Each
point has exactly |S| favorable shifts, so a union bound gives the cover.
The color of a point selects a covering translate. Shifts are offset by N
so the translation identity uses natural numbers throughout. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ (q : ℕ) (t : Fin q → ℕ) (f : ℕ → Fin q),
      (q : ℝ) * S.card ≤ C * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + t (f x) = y + N

lemma pullback_progression {N k a d q : ℕ} {S : Finset ℕ}
    {f : ℕ → Fin q} {t : Fin q → ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (cover : ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + t (f x) = y + N)
    (mono : ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) :
    ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  intro hfree
  have ha : a ∈ Finset.Icc 1 N := by simpa using (mono 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := cover a ha
  let g (i : ℕ) := b + i * d
  have hg : Function.Injective g := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range k).image g
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hg]
  have hsub : (P : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hin, hcolor⟩ := mono i (Finset.mem_range.mp hi)
    obtain ⟨y, hy, heq⟩ := cover _ hin
    rw [hcolor] at heq
    have : g i = y := by dsimp [g]; omega
    change g i ∈ S
    exact this.symm ▸ hy
  have hAP : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, by simp [hcard], ?_⟩
    ext x
    simp [P, g]
  have hle : k ≤ 1 := by exact_mod_cast hfree _ hsub hAP
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H2 := by
  intro ramsey covering K
  let k := max K 3
  have hk : 3 ≤ k := le_max_right _ _
  obtain ⟨C, hC, hcover⟩ := covering
  refine ⟨k, le_max_left _ _, C, 1, hC, zero_lt_one, ?_⟩
  filter_upwards [ramsey k hk, eventually_ge_atTop (2 : ℕ)] with N hRamsey hN
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hbound (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
      (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
      (S.card : ℝ) ≤ C * N / (log (N : ℝ)) ^ 2 := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨q, t, f, hcost, hcoverN⟩ := hcover N hN S hS hne
    have hq : log (N : ℝ) ^ 3 ≤ (q : ℝ) := by
      by_contra! hsmall
      obtain ⟨a, d, hd, hm⟩ := hRamsey q hsmall f
      exact pullback_progression hk hd hcoverN hm hfree
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    apply le_of_mul_le_mul_right _ hL
    calc
      (S.card : ℝ) * log (N : ℝ) ^ 2 * log (N : ℝ) =
          log (N : ℝ) ^ 3 * S.card := by ring
      _ ≤ (q : ℝ) * S.card := mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ C * N * log (N : ℝ) := hcost
  have hmax : r k N ≤ ⌊C * N / log (N : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨S, hS, hfree, rfl⟩
    exact Nat.le_floor (hbound S hS hfree)
  have hreal := (Nat.cast_le (α := ℝ)).mpr hmax
  have hnonneg : 0 ≤ C * (N : ℝ) / log (N : ℝ) ^ 2 := by positivity
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    hreal.trans (Nat.floor_le hnonneg)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1
