import OMAReductions.R_Erdos288_erdos_288_R5_H1_R1

open Finset
namespace OMA.R_Erdos288_erdos_288_R5_H1_R1_H2_R2

/-- Prime number theorem estimate with slack, since log Q is asymptotic to 2b/3. -/
def H1 : Prop := ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
  Nat.lcmUpto b ^ 3 ≤ (∏ p ∈ ((Ioc (b/3) b).filter Nat.Prime), p)^5

/-- A modular inverse problem involving only primes in the band.
For the weighted reciprocal sum N/Q, exclude approximations from above
with exact error 2/(d Q) and denominator at most Q^(2/3). -/
def H2 : Prop := ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
  let Q := ∏ p ∈ ((Ioc (b/3) b).filter Nat.Prime), p
  ∀ j d : ℕ, 0 < j → 2*j ≤ b → 0 < d → d^3 ≤ Q^2 →
    ¬ Q ∣ d * (∑ p ∈ ((Ioc (b/3) b).filter Nat.Prime), (if b < 2*p then 2 else if j ≤ p then 3 else 1) * (Q/p)) + 2

lemma isolate (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (M : ℕ) (dv : ∀ p ∈ S, p ∣ M) (w : ℕ → ℕ) (x p : ℕ) (hp : p ∈ S) :
    p ∣ (∑ q ∈ S, w q * (M/q)) + x ↔ p ∣ w p * (M/p) + x := by
  rw [← add_sum_erase S (fun q => w q * (M/q)) hp, add_right_comm]
  apply Nat.dvd_add_left
  apply dvd_sum
  intro q hq
  have h := mem_of_mem_erase hq
  apply dvd_mul_of_dvd_right
  apply ((Nat.coprime_primes (pr p hp) (pr q h)).mpr (ne_of_mem_erase hq).symm).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' (dv q h)]
  exact dv p hp

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R5_H1_R1.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨1,B+C+12,?_⟩
  intro b hb L S P s hs hdiv hj
  obtain ⟨j,hj,hjb,test⟩ := hj
  have ld (p : ℕ) (hp : p.Prime) (pb : p ≤ b) : p ∣ L := by
    apply Finset.dvd_lcm (s:=Icc 1 b) (f:=id)
    exact mem_Icc.mpr ⟨hp.pos,pb⟩
  have sp (p : ℕ) (h : p ∈ S) : p.Prime := (mem_filter.mp h).2
  have sd (p : ℕ) (h : p ∈ S) : p ∣ L := ld p (sp p h) (mem_Ioc.mp (mem_filter.mp h).1).2
  let A := ∑ p ∈ S, L/p
  have pa : P ∣ A+s := by
    have pos : 0 < P := prod_pos fun p h => (sp p h).pos
    have he : A+(P-1)*A = P*A := by
      conv => rhs; lhs; rw [← Nat.sub_add_cancel pos]
      ring
    have hm : Nat.ModEq P s ((P-1)*A) := by
      change ((P-1)*A)%P%P = _
      rw [Nat.mod_mod]
    apply Nat.modEq_zero_iff_dvd.mp
    apply (hm.add_left A).trans
    rw [he]
    exact (dvd_mul_right P A).modEq_zero_nat
  let Q := ∏ p ∈ ((Ioc (b/3) b).filter Nat.Prime), p
  have pr (p : ℕ) (h : p ∈ ((Ioc (b/3) b).filter Nat.Prime)) : p.Prime := (mem_filter.mp h).2
  have qp (p : ℕ) (h : p ∈ ((Ioc (b/3) b).filter Nat.Prime)) : p ∣ Q := dvd_prod_of_mem id h
  have localTest (p : ℕ) (h : p ∈ ((Ioc (b/3) b).filter Nat.Prime)) :
      p ∣ (if b < 2*p then 2 else if j ≤ p then 3 else 1) * (L/p) + 2*s ∧ ¬p ∣ s := by
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
    have big : 3 < p := by omega
    have t : p ∣ (if b < 2*p then 2 else if j ≤ p then 3 else 1) * (L/p) + 2*s := by
      split
      · have ps : p ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi⟩,hp⟩
        have a : p ∣ A+s := dvd_trans (dvd_prod_of_mem id ps) pa
        have u := (isolate S sp L sd (fun _ => 1) s p ps).mp (by simpa using a)
        simp only [one_mul] at u
        rw [← mul_add]
        exact dvd_mul_of_dvd_right u _
      · exact test p hp big (by omega) (by omega)
    refine ⟨t,?_⟩
    intro bad
    have v := (Nat.dvd_add_left (dvd_mul_of_dvd_right bad 2)).mp t
    have nw : ¬p ∣ (if b < 2*p then 2 else if j ≤ p then 3 else 1) := by
      split_ifs <;> intro e <;> have := Nat.le_of_dvd (by decide) e <;> omega
    have u := (hp.dvd_mul.mp v).resolve_left nw
    have sq : p^2 ∣ L := by
      rw [pow_two]
      exact (mul_dvd_mul_left p u).trans (by rw [Nat.mul_div_cancel' (ld p hp hi)])
    have f := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero b)).mp sq
    rw [Nat.factorization_lcmUpto _ hp] at f
    exact (Nat.log_lt_of_lt_pow (by omega : b ≠ 0) (show b < p^2 by nlinarith [show b < 3*p by omega])).not_ge f
  have combine (x : ℕ) (hx : ∀ p ∈ ((Ioc (b/3) b).filter Nat.Prime), p ∣ x) : Q ∣ x := by
    apply prod_dvd_of_isRelPrime (s:=fun p : ℕ => p)
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne)
    exact hx
  obtain ⟨c,hc⟩ := hdiv
  have qc : Q ∣ c := by
    apply combine
    intro p h
    have u := ld p (pr p h) (mem_Ioc.mp (mem_filter.mp h).1).2
    rw [hc] at u
    exact ((pr p h).dvd_mul.mp u).resolve_left (localTest p h).2
  obtain ⟨d,rfl⟩ := qc
  have pos : 0 < L := Nat.lcmUpto_pos b
  rw [hc] at pos
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at pos)
  have qpos : 0 < Q := prod_pos fun p h => (pr p h).pos
  have small : d^3 ≤ Q^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos qpos 3)
    rw [← mul_pow, ← pow_add]
    have bound : L^3 ≤ Q^5 := hB b (by omega)
    apply le_trans _ bound
    rw [hc]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hs) _
  exfalso
  apply hC b (by omega) j d hj hjb dp small
  rw [Finset.mul_sum]
  apply combine
  intro p h
  let w := fun r : ℕ => if b < 2*r then 2 else if j ≤ r then 3 else 1
  simp only [← mul_assoc]
  apply (isolate _ pr Q qp (fun r => d*w r) 2 p h).mpr
  apply ((pr p h).coprime_iff_not_dvd.mpr (localTest p h).2).dvd_of_dvd_mul_left
  have eq : L/p = s*(Q/p)*d := by
    apply Nat.eq_of_mul_eq_mul_left (pr p h).pos
    rw [Nat.mul_div_cancel' (ld p (pr p h) (mem_Ioc.mp (mem_filter.mp h).1).2),hc]
    calc
      _ = s*(p*(Q/p)*d) := by rw [Nat.mul_div_cancel' (qp p h)]
      _ = _ := by ring
  have t : p ∣ w p * (L/p) + 2*s := (localTest p h).1
  rw [eq] at t
  convert t using 1
  ring

end OMA.R_Erdos288_erdos_288_R5_H1_R1_H2_R2
