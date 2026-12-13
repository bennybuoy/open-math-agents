import OMAReductions.R_Erdos39_erdos_39_R1_H1_R1

/-!
A sparse collision criterion for dyadic blocks. Charge a repeated difference
only to the later occurrence in lexicographic order (scale, upper endpoint).
Multiplicity of earlier witnesses is irrelevant. The candidates need not be
Sidon. We discard vertices with high incoming degree, then greedily pack
the remaining graph in decreasing order.
-/

namespace OMA.R_Erdos39_erdos_39_R1_H1_R1_H1_R2

open Filter Asymptotics Finset
open scoped Classical

/-- Average number of charged pairs per candidate, with a scale-dependent
budget k. Only the ratio of candidate count to budget controls growth. -/
def H1 : Prop :=
  ∃ (g : ℕ → ℕ) (J : ℕ),
    (∀ ε > (0 : ℝ),
      (fun j : ℕ => (2 : ℝ) ^ ((1 / 2 - ε) * (j : ℝ))) =O[atTop] fun j => (g j : ℝ)) ∧
    ∀ N : ℕ, ∃ A : ℕ → Finset ℕ,
      (∀ j, A j ⊆ Ico (2 ^ j) (2 ^ (j + 1))) ∧
      ∀ j, J ≤ j → j ≤ N → ∃ k : ℕ,
        2 * (2 * k + 1) * g j ≤ (A j).card ∧
        (∑ u ∈ A j, (@Finset.filter ℕ (fun v => v < u ∧ ∃ i, ∃ a ∈ A i, ∃ b ∈ A i,
          b < a ∧ a - b = u - v ∧ ((j / 3 < i ∧ i < j) ∨ (i = j ∧ a < u))) (fun _ => Classical.propDecidable _) (A j)).card) ≤ k * (A j).card

/-- Ordered graph packing with bounded backward degree. -/
def H2 : Prop :=
  ∀ (R : ℕ → ℕ → Prop) (d : ℕ) (S : Finset ℕ),
    (∀ u ∈ S, (S.filter (R u)).card ≤ d) →
    ∃ T ⊆ S, S.card ≤ (d + 1) * T.card ∧ ∀ u ∈ T, ∀ v ∈ T, v < u → ¬ R u v

theorem packing : H2 := by
  intro R d S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    by_cases hs : S.Nonempty
    · let x := S.max' hs
      have hx : x ∈ S := S.max'_mem hs
      let D := insert x (S.filter (R x))
      let U := S \ D
      have sub : U ⊆ S := sdiff_subset
      have nx : x ∉ U := fun hu => (mem_sdiff.mp hu).2 (mem_insert_self _ _)
      have lt : U ⊂ S := ⟨sub, fun he => nx (he hx)⟩
      obtain ⟨T, ht, hc, hi⟩ := ih U lt (fun u hu =>
        (card_le_card (filter_subset_filter (R u) sub)).trans (h u (sub hu)))
      refine ⟨insert x T, insert_subset hx (ht.trans sub), ?_, ?_⟩
      · have hd : D.card ≤ d + 1 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right (h x hx) 1)
        have bound : S.card ≤ U.card + D.card := by
          exact (card_le_card (show S ⊆ U ∪ D by
            intro a ha
            by_cases ha' : a ∈ D
            · exact mem_union_right _ ha'
            · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, ha'⟩))).trans (card_union_le _ _)
        rw [card_insert_of_notMem (fun hxt => nx (ht hxt)), Nat.mul_add, Nat.mul_one]
        omega
      · intro u hu v hv hvu
        have hv' : v ∈ T := by
          rcases mem_insert.mp hv with rfl | hv
          · have hu' := S.le_max' u (insert_subset hx (ht.trans sub) hu)
            exact False.elim ((not_lt_of_ge hu') hvu)
          · exact hv
        rcases mem_insert.mp hu with rfl | hu
        · exact fun hr => (mem_sdiff.mp (ht hv')).2
            (mem_insert_of_mem (mem_filter.mpr ⟨sub (ht hv'), hr⟩))
        · exact hi u hu v hv' hvu
    · subst_vars
      simp [not_nonempty_iff_eq_empty.mp hs]

theorem prune (R : ℕ → ℕ → Prop) (S : Finset ℕ) (k : ℕ)
    (h : (∑ u ∈ S, (S.filter (R u)).card) ≤ k * S.card) :
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ u ∈ U, (U.filter (R u)).card ≤ 2 * k := by
  let f := fun u => (S.filter (R u)).card
  let U := S.filter (fun u => f u ≤ 2 * k)
  have sub : U ⊆ S := filter_subset _ _
  refine ⟨U, sub, ?_, fun u hu =>
    (card_le_card (filter_subset_filter (R u) sub)).trans (mem_filter.mp hu).2⟩
  have hb : (S \ U).card * (2 * k + 1) ≤ k * S.card := by
    calc
      _ = ∑ _u ∈ S \ U, (2 * k + 1) := by simp
      _ ≤ ∑ u ∈ S \ U, f u := by
        apply sum_le_sum
        intro u hu
        have hn := mem_sdiff.mp hu
        exact Nat.lt_of_not_ge (fun he => hn.2 (mem_filter.mpr ⟨hn.1, he⟩))
      _ ≤ ∑ u ∈ S, f u := sum_le_sum_of_subset sdiff_subset
      _ ≤ _ := h
  have he := card_sdiff_add_card_eq_card sub
  by_contra! hlt
  have hm := Nat.mul_le_mul_left k (show S.card ≤ 2 * (S \ U).card by omega)
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R1_H1_R1.H1 := by
  rintro ⟨g, J, hg, hA⟩ pack
  refine ⟨g, J, hg, ?_⟩
  intro N
  obtain ⟨A, ha, hc⟩ := hA N
  let R := fun (j u v : ℕ) => v < u ∧ ∃ i, ∃ a ∈ A i, ∃ b ∈ A i,
    b < a ∧ a - b = u - v ∧ ((j / 3 < i ∧ i < j) ∨ (i = j ∧ a < u))
  have select : ∀ j, ∃ T ⊆ A j, (J ≤ j → j ≤ N → g j ≤ T.card) ∧
      ∀ u ∈ T, ∀ v ∈ T, v < u → ¬ R j u v := by
    intro j
    by_cases hj : J ≤ j ∧ j ≤ N
    · obtain ⟨k, hk, hs⟩ := hc j hj.1 hj.2
      obtain ⟨U, hu, he, hd⟩ := prune (R j) (A j) k hs
      obtain ⟨T, ht, hb, hi⟩ := pack (R j) (2*k) U hd
      refine ⟨T, ht.trans hu, fun _ _ => ?_, hi⟩
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (2*k+1) by positivity)
      rw [Nat.mul_assoc 2 (2*k+1) T.card]
      exact hk.trans (he.trans (Nat.mul_le_mul_left 2 hb))
    · exact ⟨∅, empty_subset _, fun h1 h2 => (hj ⟨h1,h2⟩).elim, by simp⟩
  choose B sub size free using select
  refine ⟨B, fun j => (sub j).trans (ha j), ?_, size, ?_⟩
  · intro j
    have unique : ∀ u ∈ B j, ∀ v ∈ B j, ∀ a ∈ B j, ∀ b ∈ B j,
        v < u → b < a → u - v = a - b → u = a := by
      intro u hu v hv a h₁ b h₂ hvu hba he
      rcases lt_trichotomy u a with h | h | h
      · exact (free j a h₁ b h₂ hba ⟨hba, j, u, sub j hu, v, sub j hv,
          hvu, he, Or.inr ⟨rfl,h⟩⟩).elim
      · exact h
      · exact (free j u hu v hv hvu ⟨hvu, j, a, sub j h₁, b, sub j h₂,
          hba, he.symm, Or.inr ⟨rfl,h⟩⟩).elim
    intro x hx y hy z hz w hw hsum
    rcases lt_trichotomy x y with h | h | h
    · have := unique y hy x hx z hz w hw h (by omega) (by omega)
      omega
    · omega
    · have := unique x hx y hy w hw z hz h (by omega) (by omega)
      omega
  · intro i j hnear hij a ha' b hb u hu v hv hba hvu he
    exact free j u hu v hv hvu ⟨hvu, i, a, sub i ha', b, sub i hb,
      hba, he, Or.inl ⟨hnear,hij⟩⟩

end OMA.R_Erdos39_erdos_39_R1_H1_R1_H1_R2
