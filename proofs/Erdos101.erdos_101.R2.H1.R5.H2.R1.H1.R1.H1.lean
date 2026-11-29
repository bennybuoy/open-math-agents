import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1
import Mathlib

private lemma prune_aux {ι α V : Type} [DecidableEq ι] [DecidableEq α] [DecidableEq V]
    (proj : ι → α → V) (c : ℝ) (hc : 0 ≤ c) :
    ∀ k : ℕ, ∀ (A : Finset (ι × V)) (F : Finset α),
      A.card = k →
      (∀ e ∈ F, ∀ i, (i, proj i e) ∈ A) →
      ∃ T ⊆ F,
        (∀ i, ∀ e ∈ T, c ≤ ((T.filter fun f => proj i f = proj i e).card : ℝ)) ∧
        (F.card : ℝ) ≤ (T.card : ℝ) + (A.card : ℝ) * c := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A F hAk hinv
    by_cases hbad : ∃ i, ∃ v : V, (i, v) ∈ A ∧
        ((F.filter fun f => proj i f = v).card : ℝ) < c
    · obtain ⟨i, v, hiA, hGlt⟩ := hbad
      let G : Finset α := F.filter fun f => proj i f = v
      let F' : Finset α := F.filter fun f => ¬proj i f = v
      let A' : Finset (ι × V) := A.erase (i, v)
      change (G.card : ℝ) < c at hGlt
      have hinv' : ∀ e ∈ F', ∀ j, (j, proj j e) ∈ A' := by
        intro e he j
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        have hne : ¬proj i e = v := (Finset.mem_filter.mp he).2
        refine Finset.mem_erase.mpr ⟨?_, hinv e heF j⟩
        intro heq
        have hji : j = i := congrArg Prod.fst heq
        have hval : proj j e = v := congrArg Prod.snd heq
        apply hne
        calc
          proj i e = proj j e := by rw [hji]
          _ = v := hval
      have hA_lt : A'.card < k := by
        rw [← hAk]
        exact Finset.card_erase_lt_of_mem hiA
      obtain ⟨T, hTF, hgood, hbound⟩ := ih A'.card hA_lt A' F' rfl hinv'
      have hF'F : F' ⊆ F := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      have hsplit : G.card + F'.card = F.card := by
        simpa [G, F'] using
          (Finset.card_filter_add_card_filter_not (s := F) (fun f => proj i f = v))
      have hAcast : (A'.card : ℝ) = (A.card : ℝ) - 1 := by
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨(i, v), hiA⟩
        change ((A.erase (i, v)).card : ℝ) = (A.card : ℝ) - 1
        rw [Finset.card_erase_of_mem hiA, Nat.cast_sub (by omega : 1 ≤ A.card)]
        norm_num
      refine ⟨T, hTF.trans hF'F, hgood, ?_⟩
      have hsplitR : (F.card : ℝ) = (G.card : ℝ) + (F'.card : ℝ) := by
        exact_mod_cast hsplit.symm
      have hstrict : (F.card : ℝ) < (T.card : ℝ) + (A.card : ℝ) * c := by
        calc
          (F.card : ℝ) = (G.card : ℝ) + (F'.card : ℝ) := hsplitR
          _ < c + ((T.card : ℝ) + (A'.card : ℝ) * c) :=
            add_lt_add_of_lt_of_le hGlt hbound
          _ = (T.card : ℝ) + (A.card : ℝ) * c := by
            rw [hAcast]
            ring
      exact hstrict.le
    · refine ⟨F, Finset.Subset.rfl, ?_, ?_⟩
      · intro j e he
        apply le_of_not_gt
        intro hlt
        exact hbad ⟨j, proj j e, hinv e he j, hlt⟩
      · have hnonneg : 0 ≤ (A.card : ℝ) * c :=
          mul_nonneg (Nat.cast_nonneg _) hc
        linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1.H1 := by
  classical
  intro V _ _ E δ hδ hE
  let proj : Fin 3 → (V × V × V) → V :=
    ![Prod.fst, fun e => e.2.1, fun e => e.2.2]
  let A : Finset (Fin 3 × V) := Finset.univ
  let c : ℝ := (δ / 6) * (Fintype.card V : ℝ)
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  obtain ⟨T, hTE, hdeg, hbound⟩ :=
    prune_aux proj c hc A.card A E rfl (by
      intro e he i
      simp [A])
  have hAcard : (A.card : ℝ) = 3 * (Fintype.card V : ℝ) := by
    simp [A]
  refine ⟨T, hTE, ?_, ?_⟩
  · have hbound' : (E.card : ℝ) ≤
        (T.card : ℝ) + (δ / 2) * (Fintype.card V : ℝ) ^ 2 := by
      calc
        (E.card : ℝ) ≤ (T.card : ℝ) + (A.card : ℝ) * c := hbound
        _ = (T.card : ℝ) + (δ / 2) * (Fintype.card V : ℝ) ^ 2 := by
          rw [hAcard]
          dsimp [c]
          ring
    linarith
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [proj, c] using hdeg (0 : Fin 3) e he
    · simpa [proj, c] using hdeg (1 : Fin 3) e he
    · simpa [proj, c] using hdeg (2 : Fin 3) e he
