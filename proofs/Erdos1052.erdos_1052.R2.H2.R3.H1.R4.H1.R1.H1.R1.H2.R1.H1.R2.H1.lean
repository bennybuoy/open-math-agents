import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  intro t b u S hb _ hd ho he
  let T := S.filter (fun q => 2 ^ (t+1) ∣ 1 + q)
  change T.card ≤ 4
  by_contra h
  have hprod := Finset.prod_dvd_prod_of_dvd (s := T)
    (fun _ : ℕ => 2 ^ (t+1)) (fun q => 1 + q)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  simp only [Finset.prod_const, ← pow_mul] at hprod
  have hexp : 4*t+2+2 ≤ (t+1)*T.card := by
    have hc : 5 ≤ T.card := by omega
    have := Nat.mul_le_mul_left (t+1) hc
    omega
  have hdiv := dvd_trans (pow_dvd_pow 2 hexp) (dvd_trans hprod
    (Finset.prod_dvd_prod_of_subset T S (fun q => 1 + q) (Finset.filter_subset _ _)))
  have hr := dvd_trans hdiv (dvd_mul_left _ u)
  rw [he] at hr
  have hodd : Odd (∏ p ∈ S, p) := by
    clear hr hdiv hexp hprod h T he
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (ho a (by simp)).mul (ih (fun p hp => ho p (by simp [hp])))
  have hb' := Nat.mul_div_cancel' hd
  let k := b / 2 ^ (4*t+2)
  have eqb : b = 2 ^ (4*t+2) * k := hb'.symm
  have hc : 2 ^ (4*t+2+1) * 2 ∣ 2 ^ (4*t+2+1) * (k * ∏ p ∈ S, p) := by
    rw [eqb] at hr
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hr
  have hh : 2 ∣ k * ∏ p ∈ S, p := Nat.dvd_of_mul_dvd_mul_left (by positivity) hc
  exact (Nat.not_even_iff_odd.mpr (hb.mul hodd)) (even_iff_two_dvd.mpr hh)
