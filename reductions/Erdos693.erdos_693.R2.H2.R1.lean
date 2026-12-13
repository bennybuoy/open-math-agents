import OMAReductions.R_Erdos693_erdos_693_R2

namespace OMA.R_Erdos693_erdos_693_R2_H2_R1

/-- Small cofactors suffice up to six times the lower endpoint. -/
def H1 : Prop :=
  ∀ n x : ℕ, 8 ≤ n → n ≤ x → x < 6 * n →
    ∃ d q : ℕ, n < d ∧ d < 2 * n ∧ x < d * q ∧ d * q ≤ x + 6

/-- On a fixed dyadic band, the summatory count of multiples strictly
increases over every interval of polynomial length in the scale index. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    ∀ t : ℕ, 4 * 2 ^ j ≤ t → t ≤ (8 * 2 ^ j) ^ k →
      (∑ d ∈ Finset.Ioo (3 * 2 ^ j) (4 * 2 ^ j), t / d) <
        ∑ d ∈ Finset.Ioo (3 * 2 ^ j) (4 * 2 ^ j), (t + j ^ C) / d

theorem small : H1 := by
  intro n x hn hx hu
  by_cases h : x + 1 < 2 * n
  · exact ⟨x + 1, 1, by omega, h, by omega, by omega⟩
  by_cases a : x < 2 * n
  · exact ⟨n + 1, 2, by omega, by omega, by omega, by omega⟩
  by_cases b : x < 3 * n
  · exact ⟨x / 2 + 1, 2, by omega, by omega, by omega, by omega⟩
  by_cases c : x < 4 * n
  · exact ⟨x / 3 + 1, 3, by omega, by omega, by omega, by omega⟩
  by_cases e : x < 5 * n
  · exact ⟨x / 4 + 1, 4, by omega, by omega, by omega, by omega⟩
  exact ⟨x / 5 + 1, 5, by omega, by omega, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R2.H2 := by
  rintro low ⟨C, high⟩
  refine ⟨C + 1, ?_⟩
  intro k hk
  obtain ⟨J, hJ⟩ := high k hk
  refine ⟨2 ^ (J + 6), ?_⟩
  intro n hn x y h
  obtain ⟨hx, hy, hxy, gap⟩ := h
  have nx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have yn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
  have nl : 64 ≤ n := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 6 ≤ J + 6 by omega)) hn
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  let j := Nat.log 2 n - 2
  have je : Nat.log 2 n = j + 2 := by unfold j; omega
  have lower := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [je, pow_add] at lower
  rw [je, pow_succ, pow_add] at upper
  have bound : 6 ≤ Nat.log 2 n ^ (C + 1) := by
    exact le_trans (by omega : 6 ≤ Nat.log 2 n)
      (Nat.le_self_pow (by omega) _)
  suffices hit : ∃ d q : ℕ, n < d ∧ d < 2 * n ∧ x < d * q ∧
      d * q ≤ x + Nat.log 2 n ^ (C + 1) by
    obtain ⟨d, q, hd, hd', hz, hb⟩ := hit
    by_contra bad
    apply gap (d * q) _ hz (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      d, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd, hd'⟩, dvd_mul_right d q⟩⟩
  by_cases a : x < 6 * n
  · obtain ⟨d, q, u, v, w, z⟩ := low n x (by omega) nx a
    exact ⟨d, q, u, v, w, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m = 2 ∧ n ≤ 6 * 2 ^ j) ∨
      (m = 3 ∧ 6 * 2 ^ j < n) := by
    by_cases p : n ≤ 6 * 2 ^ j
    · exact ⟨2, Or.inl ⟨rfl, p⟩⟩
    exact ⟨3, Or.inr ⟨rfl, by omega⟩⟩
  let t := x / m
  have tl : 4 * 2 ^ j ≤ t := by
    unfold t
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have tu : t ≤ (8 * 2 ^ j) ^ k := by
    apply le_trans (Nat.div_le_self x m)
    apply le_trans (le_trans hxy.le yn)
    exact Nat.pow_le_pow_left (by omega) k
  have inc := hJ j (by omega) t tl tu
  obtain ⟨d, hd, step⟩ : ∃ d ∈ Finset.Ioo (3 * 2 ^ j) (4 * 2 ^ j),
      t / d < (t + j ^ C) / d := by
    by_contra! no
    exact (not_lt_of_ge (Finset.sum_le_sum no)) inc
  obtain ⟨dl, du⟩ := Finset.mem_Ioo.mp hd
  have dp : 0 < d := by omega
  let q := t / d + 1
  have qa : t < d * q := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul dp).mp (by unfold q; omega)
  have qb : d * q ≤ t + j ^ C := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp step
  have scale : 3 * j ^ C ≤ Nat.log 2 n ^ (C + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) C) (by omega)
  refine ⟨m * d, q, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [mul_assoc]
    unfold t at qa qb
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

end OMA.R_Erdos693_erdos_693_R2_H2_R1
