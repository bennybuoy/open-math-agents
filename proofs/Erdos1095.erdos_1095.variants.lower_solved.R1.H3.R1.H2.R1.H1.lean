import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1_H2_R1

open Finset

private lemma cutBatch (U : Finset ℕ) (r : ℕ) (h : r < U.card) :
    ∃ n ∈ U, (U.filter (· ≤ n)).card = r + 1 := by
  have hu := card_pos.mp (show 0 < U.card by omega)
  have ex : ∃ n : ℕ, r < (U.filter (· ≤ n)).card := by
    refine ⟨U.max' hu, ?_⟩
    rwa [filter_true_of_mem (fun a ha => le_max' U a ha)]
  let n := Nat.find ex
  have hn : r < (U.filter (· ≤ n)).card := Nat.find_spec ex
  have hs : (U.filter (· < n)).card ≤ r := by
    cases e : n with
    | zero => simp
    | succ m =>
      simp only [Nat.lt_succ_iff]
      exact le_of_not_gt (Nat.find_min ex (show m < Nat.find ex by change m < n; omega))
  have sub : U.filter (· ≤ n) ⊆ insert n (U.filter (· < n)) := by
    intro a ha
    obtain ⟨ha,le⟩ := mem_filter.mp ha
    exact mem_insert.mpr (le.eq_or_lt.imp_right fun lt => mem_filter.mpr ⟨ha,lt⟩)
  have c := (card_le_card sub).trans (card_insert_le _ _)
  refine ⟨n, ?_, by omega⟩
  by_contra bad
  apply (not_le_of_gt hn)
  apply le_trans _ hs
  apply card_le_card
  intro a ha
  rcases mem_insert.mp (sub ha) with e | t
  · exact (bad (e ▸ (mem_filter.mp ha).1)).elim
  · exact t

private lemma batches (r : ℕ) (hr : 8 ≤ r) (x M : ℝ) (hx : 0 < x)
    (U : Finset ℕ) (k : ℕ) (hk : (k : ℝ) ≤ M)
    (hu : ∀ a ∈ U, k < a ∧ (a : ℝ) ≤ M) :
    ∃ B : Finset (Finset ℕ),
      (U.card : ℝ) ≤ 2 * r * B.card + 2 * ((M - k) * x) + r ∧
      (∀ S ∈ B, S ⊆ U) ∧
      (∀ S ∈ B, S.card = r + 1 ∧ ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - b ≤ r / x) ∧
      ∀ S ∈ B, ∀ D ∈ B, S ≠ D →
        (∀ a ∈ S, ∀ b ∈ D, a < b) ∨ (∀ a ∈ S, ∀ b ∈ D, b < a) := by
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    by_cases small : U.card ≤ r
    · refine ⟨∅, ?_, by simp, by simp, by simp⟩
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_add]
      exact (show (U.card : ℝ) ≤ r by exact_mod_cast small).trans
        (le_add_of_nonneg_left (by have := sub_nonneg.mpr hk; positivity))
    obtain ⟨n,hn,cs⟩ := cutBatch U r (by omega)
    let S := U.filter (· ≤ n)
    let V := U.filter fun a => ¬ a ≤ n
    have sn : n ∈ S := mem_filter.mpr ⟨hn, le_rfl⟩
    have vs : V ⊆ U := filter_subset _ _
    have vn : n ∉ V := by simp [V]
    have ss : S ⊆ U := filter_subset _ _
    have cv : S.card + V.card = U.card := card_filter_add_card_filter_not (· ≤ n)
    rw [show S.card = r + 1 from cs] at cv
    have eq : (r : ℝ) + 1 + V.card = U.card := by exact_mod_cast cv
    obtain ⟨B,cb,sub,good,sep⟩ := ih V ⟨vs, fun t => vn (t hn)⟩ n (hu n hn).2
      (fun a ha => ⟨lt_of_not_ge (mem_filter.mp ha).2, (hu a (vs ha)).2⟩)
    have sub' : ∀ D ∈ B, D ⊆ U := fun D hd => (sub D hd).trans vs
    have rr : (8 : ℝ) ≤ r := by exact_mod_cast hr
    by_cases short : ((n : ℝ) - k) * x ≤ r
    · have fresh : S ∉ B := fun h => vn (sub S h sn)
      have before : ∀ D ∈ B, ∀ a ∈ S, ∀ b ∈ D, a < b := by
        intro D hd a ha b hb
        exact lt_of_le_of_lt (mem_filter.mp ha).2 (lt_of_not_ge (mem_filter.mp (sub D hd hb)).2)
      refine ⟨insert S B, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
        have kn : (k : ℝ) ≤ n := by exact_mod_cast (hu n hn).1.le
        linarith only [cb, eq, rr, mul_nonneg (sub_nonneg.mpr kn) hx.le]
      · intro D hd
        rcases mem_insert.mp hd with rfl | hd
        · exact ss
        · exact sub' D hd
      · intro D hd
        rcases mem_insert.mp hd with rfl | hd
        case inr => exact good D hd
        refine ⟨cs, ?_⟩
        intro a ha b hb
        have an : (a : ℝ) ≤ n := by exact_mod_cast (mem_filter.mp ha).2
        have kb : (k : ℝ) < b := by exact_mod_cast (hu b (ss hb)).1
        exact le_trans (by linarith : (a : ℝ) - b ≤ (n : ℝ) - k) ((le_div_iff₀ hx).mpr short)
      · intro A ha D hd ne
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hd with rfl | hd
        · exact (ne rfl).elim
        · exact Or.inl (before D hd)
        · exact Or.inr (fun a h b t => before A ha b t a h)
        · exact sep A ha D hd ne
    · exact ⟨B, by linarith only [eq,cb,rr,short], sub',good,sep⟩

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1_H2_R1.H1 := by
  classical
  intro r k L x U P hr hx large many hu
  have hl : 0 < L := pos_of_mul_pos_left (by linarith [(Nat.cast_nonneg (α := ℝ) r)] : 0 < L * x) hx.le
  obtain ⟨B,cb,sub,good,sep⟩ := batches r hr x (k + L) hx U k (by linarith) hu
  let A := B.filter P
  let D := B.filter fun S => ¬ P S
  have sum : A.card + D.card = B.card := card_filter_add_card_filter_not P
  obtain ⟨C,hc,size,col⟩ : ∃ C : Finset (Finset ℕ), C ⊆ B ∧ B.card ≤ 2 * C.card ∧
      ((∀ S ∈ C, P S) ∨ (∀ S ∈ C, ¬ P S)) := by
    by_cases h : A.card ≤ D.card
    · exact ⟨D, filter_subset _ _, by omega, Or.inr fun _ t => (mem_filter.mp t).2⟩
    · exact ⟨A, filter_subset _ _, by omega, Or.inl fun _ t => (mem_filter.mp t).2⟩
  refine ⟨C, ⟨?_, fun S h => good S (hc h), fun S h T t => sep S (hc h) T (hc t)⟩,
    fun S h => sub S (hc h), col⟩
  have sz : (B.card : ℝ) ≤ 2 * C.card := by exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg (α := ℝ) r), cb, large, many,
    mul_pos hl hx]
