import OMAReductions.R_Erdos423_erdos_423_R3

/-!
For each fixed cutoff K, sieve by sums of blocks of lengths 2 through K.
The gain hypothesis only concerns distinct sums in a finite band of lengths.
The band may depend on K, but the required gain depends only on the
threshold for the remaining fraction. Iterating across finitely many bands
exhausts the available mass. Finally use the narrower of the two windows,
whose translates are disjoint.
-/

namespace OMA.R_Erdos423_erdos_423_R3_H2_R1

open Erdos423 Finset Filter
open scoped Classical

/-- Greedy closure, obtained by considering the first term at least the sum. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsHofstadterSeq a → ∀ i j : ℕ, 1 ≤ i → i < j →
  (∑ l ∈ Icc i j, a l) ∈ Set.range (fun n : ℕ => a (n + 1))

/-- Whenever short blocks leave a positive fraction uncovered, a further
finite band of lengths contributes a uniform positive fraction of fresh sums. -/
def H2 : Prop :=
  let missed (a : ℕ → ℕ) (K N : ℕ) : Finset ℕ :=
    (Icc 1 N).filter fun m => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j + 1 ≤ i + K ∧
      m = ∑ l ∈ Icc i j, a l
  ∀ a : ℕ → ℕ, IsHofstadterSeq a → ∀ δ > (0 : ℝ),
  ∃ c > (0 : ℝ), ∀ K : ℕ, ∃ L : ℕ, K < L ∧ ∀ᶠ N : ℕ in atTop,
    δ * N < ((missed a K N).card : ℝ) →
      c * N ≤ (((missed a K N) \ (missed a L N)).card : ℝ)

lemma exhaust (gain : H2) (a : ℕ → ℕ) (ha : IsHofstadterSeq a)
    (δ : ℝ) (hd : 0 < δ) :
  let missed (a : ℕ → ℕ) (K N : ℕ) : Finset ℕ :=
    (Icc 1 N).filter fun m => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j + 1 ≤ i + K ∧
      m = ∑ l ∈ Icc i j, a l
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ((missed a K N).card : ℝ) ≤ δ * N := by
  intro missed
  obtain ⟨c, hc, step⟩ := gain a ha δ hd
  have iter (n : ℕ) : ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      ((missed a K N).card : ℝ) ≤ δ * N ∨
      ((missed a K N).card : ℝ) + n * c * N ≤ N := by
    induction n with
    | zero =>
      refine ⟨1, Eventually.of_forall fun N => Or.inr ?_⟩
      have h : (missed a 1 N).card ≤ N := by
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using (card_filter_le (Icc 1 N) (fun m => ¬ ∃ i j : ℕ, 1 ≤ i ∧
          i < j ∧ j + 1 ≤ i + 1 ∧ m = ∑ l ∈ Icc i j, a l))
      simpa using (show ((missed a 1 N).card : ℝ) ≤ N by exact_mod_cast h)
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨L, hKL, hL⟩ := step K
      refine ⟨L, ?_⟩
      filter_upwards [hK, hL] with N hN hg
      have sub : missed a L N ⊆ missed a K N := by
        intro m hm
        obtain ⟨hb, h⟩ := mem_filter.mp hm
        refine mem_filter.mpr ⟨hb, ?_⟩
        rintro ⟨i,j,hi,hij,hlen,he⟩
        exact h ⟨i,j,hi,hij,by omega,he⟩
      have mono : ((missed a L N).card : ℝ) ≤ (missed a K N).card := by
        exact_mod_cast card_le_card sub
      by_cases h : ((missed a K N).card : ℝ) ≤ δ * N
      · exact Or.inl (mono.trans h)
      right
      specialize hg (lt_of_not_ge h)
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at hg
      push_cast
      linarith [hN.resolve_left h]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
  obtain ⟨K, hK⟩ := iter n
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with N hN hp
  refine hN.resolve_right ?_
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hn) (show (0 : ℝ) < N by exact_mod_cast hp)
  linarith [Nat.cast_nonneg (α := ℝ) (missed a K N).card]

lemma narrow (closed : H1) (gain : H2) (a : ℕ → ℕ) (ha : IsHofstadterSeq a)
    (p q : ℕ) (hpq : p < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter (fun t => ∃ u ∈ Icc (q*t-p/2) (q*t+p/2),
        u ∉ Set.range (fun i : ℕ => a (i+1)))).card : ℝ) ≤ ε * N := by
  let missed (a : ℕ → ℕ) (K N : ℕ) : Finset ℕ :=
    (Icc 1 N).filter fun m => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j + 1 ≤ i + K ∧
      m = ∑ l ∈ Icc i j, a l
  obtain ⟨K, hK⟩ := exhaust gain a ha (ε / ↑(q+p)) (div_pos he (by exact_mod_cast (show 0 < q+p by omega)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hK
  filter_upwards [eventually_ge_atTop B] with N hN
  have hq : 0 < q := by omega
  have bound := hB ((q+p)*N) (hN.trans (Nat.le_mul_of_pos_left N (by omega)))
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  let S := (Icc 1 N).filter (fun t => ∃ u ∈ Icc (q*t-p/2) (q*t+p/2),
        u ∉ Set.range (fun i : ℕ => a (i+1)))
  have hit : ∀ t ∈ S, ∃ u ∈ Icc (q*t-p/2) (q*t+p/2),
      u ∉ Set.range (fun i : ℕ => a (i+1)) := fun t ht => (mem_filter.mp ht).2
  choose! f hf hn using hit
  have sep (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) : f s < f t := by
    have h := Nat.mul_le_mul_left q (show s + 1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    have := mem_Icc.mp (hf s hs)
    have := mem_Icc.mp (hf t ht)
    omega
  change S.card ≤ _
  apply card_le_card_of_injOn f
  · intro t ht
    change t ∈ S at ht
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
    obtain ⟨hx, hy⟩ := mem_Icc.mp (hf t ht)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have := Nat.le_mul_of_pos_right q hl
      omega
    · rw [Nat.add_mul]
      have := Nat.mul_le_mul_left q hu
      have := Nat.le_mul_of_pos_right p (hl.trans hu)
      omega
    · rintro ⟨i,j,hi,hij,_,h⟩
      exact hn t ht (h.symm ▸ closed a ha i j hi hij)
  · intro s hs t ht heq
    exact le_antisymm (le_of_not_gt fun h => (sep t s ht hs h).ne heq.symm)
      (le_of_not_gt fun h => (sep s t hs ht h).ne heq)

theorem main : H1 → H2 → OMA.R_Erdos423_erdos_423_R3.H2 := by
  intro closed gain a ha p q _ _ _ _ hne ε he
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [narrow closed gain a ha p q h ε he] with N hN
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hN
    intro t ht
    obtain ⟨hb, h, _⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hb, h⟩
  · filter_upwards [narrow closed gain a ha q p h ε he] with N hN
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hN
    intro t ht
    obtain ⟨hb, _, h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hb, h⟩

end OMA.R_Erdos423_erdos_423_R3_H2_R1
