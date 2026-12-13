import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R2

open Set AdditiveCombinatorics

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R2.H2 := by
  classical
  intro k N hk S _ cap
  let F (A : Set ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  have card (A : Set ℕ) (m : ℕ) : (F A m).card = sumRep A m := (sumRep_def A m).symm
  have memF {A : Set ℕ} {m : ℕ} {q : ℕ × ℕ} :
      q ∈ F A m ↔ q.1 + q.2 = m ∧ q.1 ∈ A ∧ q.2 ∈ A := by simp [F]
  have pick (m : ℕ) : ∃ p : ℕ × ℕ, sumRep S m = k → p ∈ F S m := by
    by_cases h : sumRep S m = k
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (F S m).card by rw [card, h]; exact hk)
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨(0, 0), fun e ↦ (h e).elim⟩
  choose p hp using pick
  let d (m : ℕ) := max (p m).1 (p m).2
  let D := d '' {m | sumRep S m = k}
  let T := S \ D
  refine ⟨T, sdiff_subset, fun m ↦ ?_, fun n ↦ ?_⟩
  · have sub : F T m ⊆ F S m := by
      intro q hq
      obtain ⟨ha, hx, hy⟩ := memF.mp hq
      exact memF.mpr ⟨ha, hx.1, hy.1⟩
    rw [← card]
    rcases (cap m).eq_or_lt with h | h
    · rw [← h, ← card]
      apply Finset.card_lt_card
      refine ⟨sub, fun rev ↦ ?_⟩
      obtain ⟨_, hx, hy⟩ := memF.mp (rev (hp m h))
      have hd : d m ∈ D := ⟨m, h, rfl⟩
      unfold d at hd
      rcases le_total (p m).1 (p m).2 with e | e
      · exact hy.2 (max_eq_right e ▸ hd)
      · exact hx.2 (max_eq_left e ▸ hd)
    · exact lt_of_le_of_lt (Finset.card_le_card sub) (by rwa [card])
  · let B := {m : ℕ | m ≤ 2*n ∧ sumRep S m = k}
    have fin : B.Finite := (finite_Iic (2*n)).subset (fun _ h ↦ h.1)
    have cover : S ∩ Icc 1 n ⊆ (T ∩ Icc 1 n) ∪ (d '' B) := by
      rintro x ⟨hx, hi⟩
      by_cases h : x ∈ D
      · obtain ⟨m, hm, rfl⟩ := h
        have he := Finset.HasAntidiagonal.mem_antidiagonal.mp
          (Finset.mem_filter.mp (hp m hm)).1
        have hn : max (p m).1 (p m).2 ≤ n := hi.2
        exact Or.inr ⟨m, ⟨by omega, hm⟩, rfl⟩
      · exact Or.inl ⟨⟨hx, h⟩, hi⟩
    exact (ncard_le_ncard cover (((finite_Icc 1 n).inter_of_right T).union
      (fin.image d))).trans ((ncard_union_le _ _).trans
        (Nat.add_le_add_left (ncard_image_le (f := d) (s := B) fin) _))
