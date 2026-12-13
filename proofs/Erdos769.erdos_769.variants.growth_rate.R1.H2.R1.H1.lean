import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1_H2_R1

/-! Subdivide one tile at a time to obtain consecutive counts. -/

open Erdos769

private theorem grid769 {d m : ℕ} (hm : 0 < m) (Q : Cube d) (hq : Q.InsideUnit) :
    ∃ G : (Fin d → Fin m) → Cube d, (∀ i, (G i).InsideUnit) ∧
      (∀ i x, (G i).Mem x → Q.Mem x) ∧
      ∀ x, Q.Mem x → ∃! i, (G i).Mem x := by
  let s := Q.side / (m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < s := div_pos hq.1 hm'
  have hms : (m : ℝ) * s = Q.side := mul_div_cancel₀ _ hm'.ne'
  let G := fun i : Fin d → Fin m =>
    Cube.mk (fun j => Q.lower j + ((i j).val : ℝ) * s) s
  have bounds (i : Fin d → Fin m) (j : Fin d) :
      Q.lower j ≤ (G i).lower j ∧ (G i).lower j + (G i).side ≤ Q.lower j + Q.side := by
    have h : ((i j).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (i j).isLt
    change Q.lower j ≤ Q.lower j + ((i j).val : ℝ) * s ∧
      Q.lower j + ((i j).val : ℝ) * s + s ≤ Q.lower j + Q.side
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith [mul_le_mul_of_nonneg_right h hs.le]⟩
  refine ⟨G, fun i => ⟨hs, fun j => ⟨(hq.2 j).1.trans (bounds i j).1,
    (bounds i j).2.trans (hq.2 j).2⟩⟩, fun i x hx j =>
    ⟨(bounds i j).1.trans (hx j).1, (hx j).2.trans_le (bounds i j).2⟩, ?_⟩
  intro x hx
  let y := fun j => (x j - Q.lower j) / s
  have hy (j : Fin d) : 0 ≤ y j := div_nonneg (sub_nonneg.mpr (hx j).1) hs.le
  let a : Fin d → Fin m := fun j => ⟨⌊y j⌋₊, (Nat.floor_lt (hy j)).mpr
    ((div_lt_iff₀ hs).mpr (by rw [hms]; linarith [(hx j).2]))⟩
  have key (i : Fin d → Fin m) (j : Fin d) :
      a j = i j ↔ (G i).lower j ≤ x j ∧ x j < (G i).lower j + (G i).side := by
    rw [Fin.ext_iff]
    change ⌊y j⌋₊ = (i j).val ↔ Q.lower j + ((i j).val : ℝ) * s ≤ x j ∧
      x j < Q.lower j + ((i j).val : ℝ) * s + s
    rw [Nat.floor_eq_iff (hy j)]
    unfold y
    rw [le_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  exact ⟨a, fun j => (key a j).mp rfl, fun i hi => funext fun j => ((key i j).mpr (hi j)).symm⟩

private theorem split769 {d k m : ℕ} (hm : 0 < m) (h : Admissible d (k+1)) :
    Admissible d (k + m^d) := by
  obtain ⟨T, ht, hu⟩ := h
  obtain ⟨G, hg, sub, cov⟩ := grid769 hm (T 0) (ht 0)
  let I := (Fin d → Fin m) ⊕ Fin k
  let U : I → Cube d := Sum.elim G (fun i => T i.succ)
  let e : I ≃ Fin (k + m^d) := Fintype.equivFinOfCardEq (by
    simp [I, Nat.add_comm])
  refine ⟨fun i => U (e.symm i), fun i => ?_, ?_⟩
  · change (U (e.symm i)).InsideUnit
    cases e.symm i with
    | inl a => exact hg a
    | inr b => exact ht b.succ
  intro x hx
  apply (e.symm.existsUnique_congr (q := fun i => (U i).Mem x) (fun _ => Iff.rfl)).mpr
  obtain ⟨i, hi, uniq⟩ := hu x hx
  cases i using Fin.cases with
  | zero =>
    obtain ⟨a, ha, ua⟩ := cov x hi
    refine ⟨Sum.inl a, ha, ?_⟩
    rintro (b|b) hb
    · exact congrArg Sum.inl (ua b hb)
    · exact (Fin.succ_ne_zero b (uniq b.succ hb)).elim
  | succ a =>
    refine ⟨Sum.inr a, hi, ?_⟩
    rintro (b|b) hb
    · exact (Fin.succ_ne_zero a (uniq 0 (sub b x hb)).symm).elim
    · exact congrArg Sum.inr (Fin.succ_injective k (uniq b.succ hb))

private theorem repeat769 {d k m : ℕ} (hm : 0 < m) (h : Admissible d (k+1)) (r : ℕ) :
    Admissible d (k + r * (m^d - 1) + 1) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have hp : 0 < m^d := pow_pos hm _
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_assoc _ (m^d - 1), Nat.sub_add_cancel hp]
    exact split769 hm ih

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R1_H2_R1.H1 := by
  intro d hd
  cases d with
  | zero => omega
  | succ n =>
    let m := 2^(n+1) - 1
    have hm : 0 < m := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
    have base : Admissible (n+1) (0+1) := by
      refine ⟨fun _ => ⟨fun _ => 0, 1⟩, fun _ => ⟨zero_lt_one, fun _ => by simp⟩,
        fun x hx => ⟨0, fun j => ?_, fun i _ => by omega⟩⟩
      simpa using hx j
    let t := m^(n+1) - 1
    refine ⟨m*t + 1, ?_⟩
    intro k hk hlt
    change k < m*t + 1 + m at hlt
    let i := k - (m*t + 1)
    have hi : i ≤ m := by unfold i; omega
    have h := repeat769 (by decide : 0 < 2) (repeat769 hm base (m-i)) (i*m^n)
    change Admissible (n+1) (0 + (m-i)*t + i*m^n*m + 1) at h
    have ht : m^n*m = t+1 := by
      unfold t
      rw [← pow_succ, Nat.sub_add_cancel (pow_pos hm _)]
    rw [zero_add, mul_assoc i, ht, mul_add, mul_one, ← add_assoc, ← add_mul,
      Nat.sub_add_cancel hi] at h
    exact (show m*t + i + 1 = k by unfold i; omega) ▸ h
