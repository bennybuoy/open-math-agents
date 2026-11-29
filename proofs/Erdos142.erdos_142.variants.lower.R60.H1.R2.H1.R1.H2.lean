import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1

/-! Lift a modular progression to the interval and orient its common difference. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1.H2 := by
  classical
  intro N k hk B hB x d hd h
  let b (i : ℕ) := (x + i • d).val
  have liftTerm (i : ℕ) (hi : i < k) :
      b i ∈ B ∧ b i ≤ N ∧ (b i : ZMod (4 * N + 1)) = x + i • d := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (h i hi)
    have hnN := (Finset.mem_Icc.mp (hB hn)).2
    have hb : b i = n := by
      dsimp [b]
      rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hb ▸ hn, hb ▸ hnN, hb ▸ he⟩
  have h0 := liftTerm 0 (by omega)
  have h1 := liftTerm 1 (by omega)
  have hne : b 0 ≠ b 1 := by
    intro he
    have he' := congrArg (fun n : ℕ => (n : ZMod (4 * N + 1))) he
    rw [h0.2.2, h1.2.2] at he'
    apply hd
    simpa using he'.symm
  have step (i : ℕ) (hi : i + 1 < k) : b (i+1) + b 0 = b i + b 1 := by
    have hu := liftTerm (i+1) hi
    have hv := liftTerm i (by omega)
    have he : ((b (i+1) + b 0 : ℕ) : ZMod (4*N+1)) = (↑(b i + b 1 : ℕ)) := by
      push_cast
      rw [hu.2.2, hv.2.2, h0.2.2, h1.2.2]
      simp only [add_nsmul, one_nsmul, zero_nsmul, add_zero]
      abel
    have hm := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (show b (i+1) + b 0 < 4*N+1 by omega),
      Nat.mod_eq_of_lt (show b i + b 1 < 4*N+1 by omega)] using hm
  rcases lt_or_gt_of_ne hne with hpos | hneg
  · let t := b 1 - b 0
    have ht : b 0 + t = b 1 := by dsimp [t]; omega
    have form (i : ℕ) (hi : i < k) : b 0 + i*t = b i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hp := ih (by omega)
        have hs := step i hi
        rw [Nat.succ_mul]
        omega
    exact ⟨b 0, t, by omega, fun i hi => form i hi ▸ (liftTerm i hi).1⟩
  · let t := b 0 - b 1
    have ht : b 1 + t = b 0 := by dsimp [t]; omega
    have form (j i : ℕ) (hi : j+i < k) : b (j+i) + i*t = b j := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hp := ih (by omega)
        have hs := step (j+i) (by omega)
        rw [Nat.succ_mul, Nat.add_succ]
        change b (j+i+1) + (i*t+t) = b j
        omega
    refine ⟨b (k-1), t, by omega, ?_⟩
    intro i hi
    have he := form (k-1-i) i (by omega)
    rw [show k-1-i+i = k-1 by omega] at he
    rw [he]
    exact (liftTerm _ (by omega)).1
