import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1_H2_R2

open Finset

private lemma square_tail (N B : ℕ) (hb : 0 < B) (t : ℕ) :
    (∑ j ∈ range t, N / (B + j + 1)^2) + N / (B + t) ≤ N / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_succ, add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    let a := B + t
    change N / (a + 1)^2 + N / (a + 1) ≤ N / a
    apply (Nat.le_div_iff_mul_le (show 0 < a by omega)).2
    have h : N / (a + 1)^2 * a ≤ N / (a + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ (show a * (a + 1) ≤ (a + 1)^2 by nlinarith))
        (Nat.div_mul_le_self _ _)
    rw [add_mul]
    exact (Nat.add_le_add_right h _).trans (by
      simpa [mul_add, add_comm] using Nat.div_mul_le_self N (a + 1))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R2.H3 := by
  intro k D
  let B := D * (k + 1) + 1
  refine ⟨B, Filter.Eventually.of_forall fun N => ?_⟩
  let A := fun j : ℕ => (range (N / (B + j + 1)^2)).image
    (fun q => (B + j + 1)^2 * (q + 1))
  let T := (range N).biUnion A
  refine ⟨(range (k + 1)).biUnion (fun i => T.image (fun x => i + x)), ?_, ?_⟩
  · have ht : T.card ≤ N / B := by
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum (fun j _ => card_image_le.trans (le_of_eq (card_range _)))).trans
        ((Nat.le_add_right _ _).trans (square_tail N B (by unfold B; omega) N))
    apply le_trans (Nat.mul_le_mul_left D card_biUnion_le)
    apply le_trans (Nat.mul_le_mul_left D (sum_le_sum (fun i _ => card_image_le.trans ht)))
    rw [sum_const, card_range, smul_eq_mul, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show D * (k + 1) ≤ B by unfold B; omega)).trans
      (Nat.mul_div_le N B)
  intro n hn hkn i hi m hm hd
  have hpos : 0 < n - i := by omega
  have hle := Nat.le_of_dvd hpos hd
  have hmn : m ≤ N := by nlinarith [show n - i ≤ N by omega]
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_image.mpr
    ⟨n - i, ?_, by omega⟩⟩
  refine mem_biUnion.mpr ⟨m - (B + 1), mem_range.mpr (by omega), ?_⟩
  unfold A
  rw [show B + (m - (B + 1)) + 1 = m by omega]
  obtain ⟨q, hq⟩ := hd
  cases q with
  | zero => simp [hq] at hpos
  | succ q =>
    refine mem_image.mpr ⟨q, mem_range.mpr ?_, hq.symm⟩
    apply (Nat.le_div_iff_mul_le (pow_pos (show 0 < m by omega) 2)).2
    rw [mul_comm, ← hq]
    omega
