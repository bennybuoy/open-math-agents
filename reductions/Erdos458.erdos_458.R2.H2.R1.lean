import OMAReductions.R_Erdos458_erdos_458_R2

namespace OMA.R_Erdos458_erdos_458_R2_H2_R1

/-- Bertrand's bound ensures that removing one prime factor from any
power in the gap brings it below the lower endpoint. -/
def H1 : Prop :=
  ∀ i : ℕ, Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i

/-- A multiplicative sparsity estimate on the distinct bases of proper
prime powers in consecutive prime gaps starting at 3 or later. -/
def H2 : Prop :=
  by
    classical
    exact ∀ i : ℕ, 0 < i →
      let p := Nat.nth Nat.Prime i
      let q := Nat.nth Nat.Prime (i + 1)
      (∏ r ∈ ((Finset.Icc 2 p).filter fun r =>
        Nat.Prime r ∧ ∃ e : ℕ, 2 ≤ e ∧ p < r ^ e ∧ r ^ e < q), r) < p

open Erdos458

private theorem divides_initial (p n : ℕ) (hn : 0 < n) (hle : n ≤ p) :
    n ∣ lcm_upto p :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hn, hle⟩)

theorem main : H1 → H2 → OMA.R_Erdos458_erdos_458_R2.H2 := by
  classical
  intro hgap hprod k _
  let i := k + 1
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i + 1)
  let bases := (Finset.Icc 2 p).filter fun r =>
        Nat.Prime r ∧ ∃ e : ℕ, 2 ≤ e ∧ p < r ^ e ∧ r ^ e < q
  let B := ∏ r ∈ bases, r
  have hq : 0 < q := (Nat.prime_nth_prime (i + 1)).pos
  have hshort : q ≤ 2 * p := hgap i
  have hb : B < p := hprod i (Nat.succ_pos k)
  have hbpos : 0 < B := by
    apply Finset.prod_pos
    intro r hr
    exact lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hl : 0 < lcm_upto p := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro n hn
    exact Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  have heq : (Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext Nat.prime_iff.symm
  rw [heq]
  change lcm_upto (q - 1) < p * lcm_upto p
  refine lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hbpos hl) ?_)
    (Nat.mul_lt_mul_of_pos_right hb hl)
  apply Finset.lcm_dvd
  intro n hn
  obtain ⟨hnpos, hnle⟩ := Finset.mem_Icc.mp hn
  change n ∣ B * lcm_upto p
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r e hr hd
  have hlt : r ^ e < q := by
    have := Nat.le_of_dvd hnpos hd
    omega
  by_cases hsmall : r ^ e ≤ p
  · exact dvd_mul_of_dvd_right (divides_initial p _ (pow_pos hr.pos _) hsmall) _
  cases e with
  | zero =>
    have hp : 0 < p := (Nat.prime_nth_prime i).pos
    simp only [pow_zero] at hsmall
    omega
  | succ a =>
    have hprev : r ^ a ≤ p := by
      rw [pow_succ'] at hlt
      have := Nat.mul_le_mul_right (r ^ a) hr.two_le
      omega
    have hbase : r ≤ p := by
      have hdiv : r ∣ r ^ (a + 1) := by rw [pow_succ']; exact dvd_mul_right _ _
      exact Nat.le_nth_of_lt_nth_succ
        ((Nat.le_of_dvd (pow_pos hr.pos _) hdiv).trans_lt hlt) hr
    have ha : a ≠ 0 := by
      intro he
      subst a
      exact hsmall (by simpa using hbase)
    have hmem : r ∈ bases := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr.two_le, hbase⟩, hr, a + 1, by omega, lt_of_not_ge hsmall, hlt⟩
    rw [pow_succ']
    exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun x : ℕ => x) hmem)
      (divides_initial p _ (pow_pos hr.pos _) hprev)

end OMA.R_Erdos458_erdos_458_R2_H2_R1
