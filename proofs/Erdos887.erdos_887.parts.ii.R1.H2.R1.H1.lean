import OMAReductions.R_Erdos887_erdos_887_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R1_H2_R1.H1 := by
  intro M n d q hM hn hd hp
  have hq : q < d := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d h]
  let g := d - q
  have e : g + q = d := Nat.sub_add_cancel hq.le
  have diff : d ^ 2 - n = d * g := by
    apply Nat.sub_eq_of_eq_add
    nlinarith [congrArg (fun x : ℕ => d * x) e]
  rw [diff, mul_pow] at hp
  -- Cancel n² after replacing d⁴ by its lower bound n².
  have hg : g ^ 4 < M * n := by
    by_contra! h
    apply hp.not_ge
    calc
      M * n ^ 3 = n ^ 2 * (M * n) := by ring
      _ ≤ (d ^ 2) ^ 2 * g ^ 4 := Nat.mul_le_mul (Nat.pow_le_pow_left hd.le 2) h
      _ = d ^ 4 * g ^ 4 := by ring
  let s := Nat.sqrt (4 * n) + 1
  have hs : 4 * n < s ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have bound : g ^ 2 ≤ M * s := by
    by_contra! h
    have hm : M ≤ M ^ 2 := by nlinarith
    have hn' : n ≤ s ^ 2 := by omega
    nlinarith only [hg, Nat.mul_le_mul hm hn', Nat.pow_le_pow_left h.le 2]
  have gap : g ^ 2 + 4 * n = (d + q) ^ 2 := by
    rw [hn, ← e]
    ring
  suffices d + q ≤ s + M by unfold s at *; omega
  by_contra! h
  nlinarith only [Nat.pow_le_pow_left h.le 2, gap, hs, bound,
    Nat.zero_le (M * s), Nat.zero_le (M ^ 2)]
