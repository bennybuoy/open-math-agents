import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H1_R1.H1 := by
  intro i x y hx _ absorb q hq hd
  by_contra! hi
  let g := Nat.gcd x y
  have hg : g ∣ x := Nat.gcd_dvd_left x y
  have hpow (k : ℕ) := hq.pow_dvd_iff_le_factorization (k := k)
    (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hg hx))
  have hnext : q ^ (g.factorization q + 1) ∣ x := by
    rw [pow_succ, ← Nat.mul_div_cancel' hg]
    exact Nat.mul_dvd_mul ((hpow _).mpr le_rfl) hd
  have hcommon : q ^ (g.factorization q + 1) ∣ g :=
    Nat.dvd_gcd hnext (absorb q _ hq hi (Nat.succ_pos _) hnext)
  exact Nat.not_succ_le_self _ ((hpow _).mp hcommon)
