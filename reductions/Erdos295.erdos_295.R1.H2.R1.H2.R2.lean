import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1

namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2

open Filter Finset

/-- Comparing sorted terms with the consecutive block bounds the number
of terms beyond 6N, each of which costs order 1/N in harmonic mass. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (S : Finset ℕ),
    ((N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A) → S.card = m+2 → (∀ x ∈ S, N ≤ x) →
    1 ≤ ∑ x ∈ S, (1 / (x : ℚ)) → (S.filter (6*N < ·)).card ≤ K

/-- The bounded-height case. Primes near the top of the consecutive
block must be repeated in the exceptional denominators, whose combined
product above 6N can be made too small by choosing D large. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ E : ℕ, 0 < E ∧ ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (S : Finset ℕ),
    ((N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A) → S.card = m+2 → (∀ x ∈ S, N ≤ x) →
    (∀ x ∈ S, x ≤ (max (6*N) (2^(N/E)) : ℕ)) → ∑ x ∈ S, (1 / (x : ℚ)) ≠ 1

/-- One-sided separation at two exponential scales. Only strict undershoots
are considered, with no Egyptian representation assumed for the gap. -/
def H3 : Prop :=
  ∀ A K E : ℕ, 0 < E → ∃ D : ℕ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (m : ℕ) (T : Finset ℕ), ((N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A) → T.card < m+2 →
    (∀ x ∈ T, N ≤ x) → (∀ x ∈ T, x ≤ (max (6*N) (2^(N/D)) : ℕ)) →
    (∑ x ∈ T, (1 / (x : ℚ))) < 1 →
    (K : ℚ) / (max (6*N) (2^(N/E)) : ℕ) < 1 - ∑ x ∈ T, (1 / (x : ℚ))

lemma descend (sep : H3) (A K j k E : ℕ) (hE : 0 < E) (hj : K ≤ k+j) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (S : Finset ℕ),
      ((N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A) → S.card = m+2 → (∀ x ∈ S, N ≤ x) →
      (∑ x ∈ S, (1 / (x : ℚ))) = 1 →
      (S.filter (6*N < ·)).card ≤ K →
      (S.filter ((max (6*N) (2^(N/E)) : ℕ) < ·)).card ≤ k := by
  induction j generalizing E k with
  | zero =>
    filter_upwards with N m S _ _ _ _ hk
    exact (card_le_card (show S.filter ((max (6*N) (2^(N/E)) : ℕ) < ·) ⊆ S.filter (6*N < ·) from
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        lt_of_le_of_lt (le_max_left _ _) (mem_filter.mp hx).2⟩)).trans (by omega)
  | succ j ih =>
    obtain ⟨D, hD, hs⟩ := sep A K E hE
    filter_upwards [hs, ih (k+1) (D+E) (by omega) (by omega), eventually_ge_atTop 1]
      with N hn recN hN
    intro m S hb hc hl he hk
    have bound := recN m S hb hc hl he hk
    let U := S.filter ((max (6*N) (2^(N/E)) : ℕ) < ·)
    let T := S.filter (fun x => ¬ (max (6*N) (2^(N/E)) : ℕ) < x)
    have sub : U ⊆ S.filter ((max (6*N) (2^(N/(D+E))) : ℕ) < ·) := by
      intro x hx
      obtain ⟨h, hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h, lt_of_le_of_lt (max_le_max le_rfl
        (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega) hE))) hx'⟩
    change U.card ≤ k
    by_contra! hu
    have eq := eq_of_subset_of_card_le sub (by omega)
    have small : ∀ x ∈ T, x ≤ (max (6*N) (2^(N/D)) : ℕ) := by
      intro x hx
      obtain ⟨h, ht⟩ := mem_filter.mp hx
      by_contra! hx'
      apply ht
      have hh : x ∈ U := by
        rw [eq]
        exact mem_filter.mpr ⟨h, lt_of_le_of_lt (max_le_max le_rfl
          (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega) hD))) hx'⟩
      exact (mem_filter.mp hh).2
    have ct : U.card + T.card = S.card := card_filter_add_card_filter_not (max (6*N) (2^(N/E)) < ·)
    have mass : (∑ x ∈ U, (1 / (x : ℚ))) + ∑ x ∈ T, (1 / (x : ℚ)) = 1 :=
      (sum_filter_add_sum_filter_not S ((max (6*N) (2^(N/E)) : ℕ) < ·) _).trans he
    have pos : 0 < ∑ x ∈ U, (1 / (x : ℚ)) := by
      apply sum_pos _ (card_pos.mp (by omega))
      intro x hx
      have h := hl x (mem_filter.mp hx).1
      have : 0 < x := by omega
      positivity
    have gap := hn m T hb (by omega) (fun x hx => hl x (mem_filter.mp hx).1)
      small (by linarith)
    have uk : U.card ≤ K := (card_le_card (show U ⊆ S.filter (6*N < ·) from
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        lt_of_le_of_lt (le_max_left _ _) (mem_filter.mp hx).2⟩)).trans hk
    have cp : 0 < (max (6*N) (2^(N/E)) : ℕ) := lt_of_lt_of_le (by omega : 0 < 6*N) (le_max_left _ _)
    have upper : (∑ x ∈ U, (1 / (x : ℚ))) ≤ (K : ℚ) / (max (6*N) (2^(N/E)) : ℕ) := by
      calc
        _ ≤ ∑ _x ∈ U, (1 / ((max (6*N) (2^(N/E)) : ℕ) : ℚ)) := by
          apply sum_le_sum
          intro x hx
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (mem_filter.mp hx).2.le)
        _ = (U.card : ℚ) / (max (6*N) (2^(N/E)) : ℕ) := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast uk) (by positivity)
    linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos295_erdos_295_R1_H2_R1.H2 := by
  intro count bounded sep A
  obtain ⟨K, hK⟩ := count A
  obtain ⟨E, hE, hs⟩ := bounded A
  filter_upwards [hK, hs, descend sep A K K 0 E hE (by omega)] with N hn hno hd
  intro m a mono lower scaled
  dsimp only
  intro _ q z hq ha hz hr
  let P := univ.image a
  let S := insert z (insert q P)
  have nq : q ∉ P := by
    simp only [P, mem_image]
    rintro ⟨i, _, rfl⟩
    exact lt_irrefl _ (ha i)
  have nz : z ∉ insert q P := by
    simp only [P, mem_insert, mem_image]
    rintro (h | ⟨i, _, h⟩)
    · exact hz.ne h.symm
    · exact ((ha i).trans hz).ne h
  have hc : S.card = m+2 := by
    rw [show S = insert z (insert q P) from rfl, card_insert_of_notMem nz,
      card_insert_of_notMem nq, show P = univ.image a from rfl, card_image_of_injective _ mono.injective]
    simp
  have hl : ∀ x ∈ S, N ≤ x := by
    simp only [S, P, mem_insert, mem_image]
    rintro x (rfl | rfl | ⟨i, _, rfl⟩)
    · exact hq.trans hz.le
    · exact hq
    · exact lower i
  have he : (∑ x ∈ S, (1 / (x : ℚ))) = 1 := by
    unfold S
    rw [sum_insert nz, sum_insert nq]
    unfold P
    rw [sum_image mono.injective.injOn]
    linarith
  have hzero := hd m S scaled hc hl he (hn m S scaled hc hl he.ge)
  refine hno m S scaled hc hl ?_ he
  intro x hx
  by_contra! ht
  have := card_pos.mpr (show (S.filter ((max (6*N) (2^(N/E)) : ℕ) < ·)).Nonempty from
    ⟨x, mem_filter.mpr ⟨hx, ht⟩⟩)
  omega

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2
