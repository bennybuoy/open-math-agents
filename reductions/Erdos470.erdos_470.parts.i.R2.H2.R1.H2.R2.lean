import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1

namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1_H2_R2

/- At excess two the only possible small divisor is one. Writing a = σ(m)/2,
the half-deficit of mp is u = mp - a(p+1). The equation for the last
prime becomes u(q+1) = mp - 1, so only m and p need to be searched. -/

def H1 : Prop :=
  ∀ m : ℕ, Odd m → ∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ 2

def H2 : Prop :=
  ∃ m p : ℕ,
    let s := ∑ d ∈ m.divisors, d
    let a := s / 2
    let u := m*p - a*(p+1)
    let q := (m*p-1)/u - 1
    Odd m ∧ Even s ∧ p.Prime ∧ 2 < p ∧ a*(p+1) < m*p ∧
    u ∣ m*p-1 ∧ p < q ∧ q.Prime ∧ m.Coprime (p*q)

theorem gap_two : H1 := by
  intro m hm S sub total
  have small : S ⊆ ({1} : Finset ℕ) := by
    intro d hd
    obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp (sub hd)
    have pos := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero nz)
    have bound : d ≤ 2 := by
      rw [← total]
      exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    obtain ⟨k,hk⟩ := hm.of_dvd_nat dvd
    exact Finset.mem_singleton.mpr (by omega)
  have le : ∑ d ∈ S, d ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset_of_nonneg small (by intros; omega)
  simp [total] at le

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H2 := by
  rintro gap ⟨m,p,h⟩
  let s := ∑ d ∈ m.divisors, d
  let a := s / 2
  let u := m*p - a*(p+1)
  let q := (m*p-1)/u - 1
  change Odd m ∧ Even s ∧ p.Prime ∧ 2 < p ∧ a*(p+1) < m*p ∧
    u ∣ m*p-1 ∧ p < q ∧ q.Prime ∧ m.Coprime (p*q) at h
  obtain ⟨hm,⟨k,hk⟩,hp,pl,lt,dvd,pq,hq,cop⟩ := h
  have sa : s = 2*a := by omega
  have am : a < m := by
    by_contra! ge
    have := Nat.mul_le_mul_right p ge
    nlinarith
  let b := m-a
  have mb : m = a+b := by omega
  have up : 0 < u := by omega
  have bp : b*p = a+u := by
    have eq : u + a*(p+1) = m*p := Nat.sub_add_cancel lt.le
    rw [mb] at eq
    nlinarith
  let v := b*q-a
  have bv : b*q = a+v := by
    have := Nat.mul_lt_mul_of_pos_left pq (show 0 < b by omega)
    omega
  have uv : u < v := by
    have := Nat.mul_lt_mul_of_pos_left pq (show 0 < b by omega)
    omega
  have quot : q+1 = (m*p-1)/u := by omega
  have last : u*(q+1)+1 = m*p := by
    rw [quot, Nat.mul_div_cancel' dvd]
    omega
  have prod : u*v + b = a*m := by
    calc
      _ = b*(u*(q+1)+1) - u*(a+b) := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        linear_combination u * bv
      _ = a*m := by
        rw [last, ← mb, show b*(m*p) = m*(b*p) by ring, bp, Nat.mul_add,
          Nat.mul_comm u m, Nat.add_sub_cancel, Nat.mul_comm]
  refine ⟨m,2*b,2,2*u,2*v,?_⟩
  have dx : 2*b*p = s+2*u := by rw [Nat.mul_assoc,bp,sa]; ring
  have dy : 2*b*q = s+2*v := by rw [Nat.mul_assoc,bv,sa]; ring
  have dp : (s+2*u)/(2*b) = p := by rw [← dx, Nat.mul_div_cancel_left _ (by omega)]
  have dq : (s+2*v)/(2*b) = q := by rw [← dy, Nat.mul_div_cancel_left _ (by omega)]
  dsimp only
  rw [show (∑ d ∈ m.divisors, d) = s from rfl, dp, dq]
  refine ⟨hm,by omega,by omega,by omega,by omega,?_,⟨p,dx.symm⟩,⟨q,dy.symm⟩,
    hp,hq,le_rfl,pl,pq,cop,gap m hm⟩
  rw [show s+2*b = 2*m by omega, sa]
  linear_combination 4 * prod

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1_H2_R2
