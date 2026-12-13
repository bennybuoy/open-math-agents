import OMAReductions.R_Erdos456_erdos_456_parts_ii_R2_H2_R1

open Nat Filter
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R2_H2_R1.H3 := by
  intro B E hB hE
  choose T hT using fun r => eventually_atTop.1 ((hB r).and (hE r))
  let A : Set ℕ := {n | ∀ m ≤ n, T m ≤ n →
    ∃ r : ℕ, m ≤ r ∧ n ∉ B r ∧ n ∉ E r}
  refine ⟨A, ?_, fun M => eventually_inf_principal.2 ?_⟩
  · generalize hA : A = D
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (T k),
      eventually_ge_atTop 1] with N hNk hNT hN
    -- One witness at the largest active index meets every earlier requirement.
    let S := (Finset.range (N+1)).filter fun m => T m ≤ N
    have hs : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hNT⟩
    let r := S.max' ⟨k, hs⟩
    have hkr : k ≤ r := Finset.le_max' S k hs
    obtain ⟨hb, he⟩ := hT r N (Finset.mem_filter.1 (S.max'_mem ⟨k, hs⟩)).2
    have cover : ∀ n < N, n ∈ D ∨ n ∈ B r ∨ n ∈ E r := by
      intro n hn
      by_cases b : n ∈ B r
      · exact .inr (.inl b)
      by_cases e : n ∈ E r
      · exact .inr (.inr e)
      left
      rw [← hA]
      intro m hm ht
      exact ⟨r, Finset.le_max' S m (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), ht.trans hn.le⟩), b, e⟩
    have total : ∀ j ≤ N, j ≤ count (· ∈ D) j + count (· ∈ B r) j +
        count (· ∈ E r) j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        specialize ih (by omega)
        rw [count_succ, count_succ, count_succ]
        have := cover j hj
        split_ifs <;> first | omega | tauto
    have bound : (k+1) * (N - count (· ∈ D) N) ≤ 2*N := by
      have := total N le_rfl
      calc
        _ ≤ (r+1) * (count (· ∈ B r) N + count (· ∈ E r) N) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := by rw [mul_add]; omega
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    have ha : (count (· ∈ D) N : ℝ) ≤ N := by exact_mod_cast Nat.count_le _
    have hreal : ((k : ℝ)+1) * ((N : ℝ) - count (· ∈ D) N) ≤ 2*N := by
      rw [← Nat.cast_sub (Nat.count_le _)]
      exact_mod_cast bound
    have hratio : (count (· ∈ D) N : ℝ) / N ≤ 1 :=
      (div_le_iff₀ hpos).2 (by rw [one_mul]; exact ha)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hratio), neg_sub,
      ← div_self hpos.ne', ← sub_div, div_lt_iff₀ hpos]
    have hsmall := (div_lt_iff₀ (by positivity : (0 : ℝ) < k+1)).1 hk
    have htwo : (2 : ℝ) < (k+1 : ℝ) * ε := by linarith only [hsmall]
    have hfinal := hreal.trans_lt (mul_lt_mul_of_pos_right htwo hpos)
    rw [mul_assoc] at hfinal
    exact lt_of_mul_lt_mul_left hfinal (by positivity)
  · filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (T M)] with n hn ht
    exact fun ha => ha M hn ht
