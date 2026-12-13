import OMAReductions.R_Erdos839_erdos_839_parts_i_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R1.H1 := by
  intro a C n ha hC hn hbound
  let g := fun i : ℕ => a (i + 1) - a i
  have hg (i : ℕ) : 0 < g i := Nat.sub_pos_of_lt (ha (Nat.lt_succ_self i))
  have tel (k : ℕ) (hk : n ≤ k) : (∑ i ∈ Ico n k, g i) + a n = a k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, add_right_comm, ih]
      exact Nat.add_sub_of_le (ha.monotone (Nat.le_succ k))
  let s := Ico n (2 * n)
  let t := Ioc 0 (4 * C)
  let bad := s.filter (fun i => g i ∉ t)
  have hlarge : bad.card * (4 * C) ≤ 2 * C * n := by
    calc
      _ = ∑ _i ∈ bad, 4 * C := by simp
      _ ≤ ∑ i ∈ bad, g i := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2
        exact le_of_not_ge fun hle => h (mem_Ioc.mpr ⟨hg i, hle⟩)
      _ ≤ ∑ i ∈ s, g i := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ 2 * C * n := by
        have h := tel (2 * n) (by omega)
        unfold s
        omega
  have hb : 2 * bad.card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * C by omega)
    nlinarith
  let count := fun d : ℕ => (s.filter (fun i => g i = d)).card
  obtain ⟨d, hd, hmax⟩ := exists_max_image t count
    (show t.Nonempty from ⟨1, mem_Ioc.mpr (by omega)⟩)
  have hsmall : (s.filter (fun i => g i ∈ t)).card ≤ 4 * C * count d := by
    rw [← sum_card_fiberwise_eq_card_filter]
    calc
      _ ≤ ∑ _j ∈ t, count d := sum_le_sum hmax
      _ = _ := by simp [t]
  have hsplit : (s.filter (fun i => g i ∈ t)).card + bad.card = n := by
    unfold bad
    rw [card_filter_add_card_filter_not]
    simp [s]
    omega
  refine ⟨d, (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2, ?_⟩
  have hcount : n ≤ 8 * C * count d := by nlinarith
  apply hcount.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_, (ha.monotone (mem_Ico.mp hi).2).trans hbound⟩
  rw [← he]
  exact (Nat.add_sub_of_le (ha.monotone (Nat.le_succ i))).symm
