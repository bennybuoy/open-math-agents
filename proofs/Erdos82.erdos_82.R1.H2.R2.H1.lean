import OMAReductions.R_Erdos82_erdos_82_R1_H2_R2

/-! Greedy pruning in blocks of fixed length, each retaining half the pool. -/

open Filter SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R1_H2_R2.H1 := by
  intro M
  let B := 4 * M + 2
  have bp : 0 < B := by unfold B; omega
  let C := 4 * B
  refine ⟨C, by unfold C; omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * C)] with k hk
  intro G
  apply or_iff_not_imp_left.mpr
  intro bad
  let V := Fin (2 ^ k)
  let D : ℕ := 2 ^ (k / 2)
  have cd : C ≤ D := le_trans (by omega : C ≤ k / 2) (Nat.lt_two_pow_self.le)
  let good := fun (n : ℕ) (T : Finset V) =>
    ∃ A : Finset V, A ⊆ T ∧ n ≤ A.card ∧
      ∃ r : V → ℕ, Set.InjOn r (A : Set V) ∧
        ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, r u < r v → r u < r w →
          (G.Adj u v ↔ G.Adj u w)
  have step (T : Finset V) (ht : D ≤ T.card) :
      ∃ u ∈ T, ∃ U : Finset V, U ⊆ T ∧ u ∉ U ∧
        (∀ v ∈ U, ∀ w ∈ U, G.Adj u v ↔ G.Adj u w) ∧
        C * T.card ≤ C * U.card + 2 * T.card := by
    have fail := not_exists.mp bad T
    have fail := not_and.mp fail ht
    push Not at fail
    obtain ⟨u, hu, hf⟩ := fail
    let P := fun v => G.Adj u v
    let Q := fun v => v ≠ u ∧ ¬ G.Adj u v
    have eq : T.filter Q = (T.filter (fun v => ¬ P v)).erase u := by
      ext v
      simp [Q, P, and_left_comm]
    have count : (T.filter P).card + (T.filter Q).card + 1 = T.card := by
      have h := Finset.card_filter_add_card_filter_not (s := T) P
      have hm : u ∈ T.filter (fun v => ¬ P v) := by simp [hu, P]
      rw [eq, Nat.add_assoc, Finset.card_erase_add_one hm]
      exact h
    have hc := congrArg (C * ·) count
    simp only [Nat.mul_add, Nat.mul_one] at hc
    by_cases small : C * (T.filter P).card < T.card
    · refine ⟨u, hu, T.filter Q, Finset.filter_subset _ _, by simp [Q], ?_, by omega⟩
      intro v hv w hw
      exact iff_of_false (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hw).2.2
    · have sm : C * (T.filter Q).card < T.card := hf (le_of_not_gt small)
      refine ⟨u, hu, T.filter P, Finset.filter_subset _ _, by simp [P], ?_, by omega⟩
      intro v hv w hw
      exact iff_of_true (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
  have blocks (q : ℕ) : ∀ T : Finset V, D * 2 ^ q ≤ T.card → good (B * q) T := by
    induction q with
    | zero =>
      intro T _
      exact ⟨∅, Finset.empty_subset _, by simp, fun _ => 0, by simp, by simp⟩
    | succ q ih =>
      let d := D * 2 ^ q
      have dd : D ≤ d := Nat.le_mul_of_pos_right _ (by positivity)
      have block (i : ℕ) (hi : i ≤ B) : ∀ T : Finset V,
          (B + i) * d ≤ B * T.card → good (B * q + i) T := by
        induction i with
        | zero =>
          intro T h
          simp only [Nat.add_zero] at *
          exact ih T (Nat.le_of_mul_le_mul_left h bp)
        | succ i rec =>
          intro T h
          have lo : d ≤ T.card := Nat.le_of_mul_le_mul_left
            ((Nat.mul_le_mul_right d (show B ≤ B + i.succ by omega)).trans h) bp
          obtain ⟨u, hu, U, sub, out, row, size⟩ := step T (dd.trans lo)
          have next : (B + i) * d ≤ B * U.card := by
            unfold C at size
            rw [Nat.mul_assoc, Nat.mul_assoc] at size
            rw [← Nat.add_assoc, Nat.add_mul, one_mul] at h
            have bound' := Nat.mul_le_mul_right d (show B + i + 1 ≤ 2 * B by omega)
            rw [Nat.add_mul, one_mul, Nat.mul_assoc] at bound'
            by_contra! lt
            have big : 2 * d ≤ T.card := by omega
            have aux := Nat.mul_le_mul_right (T.card - 2 * d) bp
            rw [Nat.one_mul, Nat.mul_sub, Nat.mul_left_comm B 2] at aux
            omega
          obtain ⟨A, asub, ha, r, inj, rows⟩ := rec (by omega) U next
          have ua : u ∉ A := fun x => out (asub x)
          let s := fun v => if v = u then 0 else r v + 1
          have sr (v : V) (hv : v ∈ A) : s v = r v + 1 :=
            if_neg (show v ≠ u from fun e => ua (e ▸ hv))
          refine ⟨insert u A, Finset.insert_subset hu (asub.trans sub),
            by rw [Finset.card_insert_of_notMem ua]; omega, s, ?_, ?_⟩
          · intro v hv w hw e
            rcases Finset.mem_insert.mp hv with rfl | va <;>
              rcases Finset.mem_insert.mp hw with rfl | wa
            · rfl
            · rw [sr _ wa] at e
              simp [s] at e
            · rw [sr _ va] at e
              simp [s] at e
            · rw [sr _ va, sr _ wa] at e
              exact inj va wa (by omega)
          · intro x hx v hv w hw lv lw
            have su : s u = 0 := by simp [s]
            rcases Finset.mem_insert.mp hv with rfl | va
            · omega
            rcases Finset.mem_insert.mp hw with rfl | wa
            · omega
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact row v (asub va) w (asub wa)
            rw [sr _ hx, sr _ va] at lv
            rw [sr _ hx, sr _ wa] at lw
            exact rows x hx v va w wa (by omega) (by omega)
      intro T h
      rw [Nat.mul_succ]
      apply block B le_rfl
      rw [Nat.add_mul, ← Nat.mul_two, Nat.mul_assoc]
      rw [pow_succ, ← Nat.mul_assoc] at h
      exact Nat.mul_le_mul_left B h
  have h : D * 2 ^ (k / 2) ≤ (Finset.univ : Finset V).card := by
    simp only [V, Finset.card_univ, Fintype.card_fin, D, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A, _, ha, rest⟩ := blocks _ _ h
  refine ⟨A, le_trans ?_ ha, rest⟩
  have e := Nat.mul_le_mul_left M (show k ≤ 2 * (k / 2) + 1 by omega)
  have m : M ≤ k / 2 := by unfold C B at hk; omega
  unfold B
  rw [Nat.add_mul, Nat.mul_assoc]
  rw [Nat.mul_add, Nat.mul_left_comm M 2, Nat.mul_one] at e
  omega
