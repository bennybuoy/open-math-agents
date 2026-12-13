import OMAReductions.R_Erdos5_erdos_5_variants_limit_point_set_R2

namespace OMA.R_Erdos5_erdos_5_variants_limit_point_set_R2_H2_R1
open Finset Nat
open scoped Classical

/-- Cauchy–Schwarz with the zero bins removed. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (f : ℕ → ℕ),
    (∑ r ∈ A, f r)^2 + (A.filter fun r => f r = 0).card * (∑ r ∈ A, (f r)^2)
      ≤ A.card * (∑ r ∈ A, (f r)^2)

theorem support_bound : H1 := by
  intro A f
  have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun r => if ¬ f r = 0 then 1 else 0) f
  have he (r : ℕ) : (if ¬ f r = 0 then 1 else 0) * f r = f r := by
    by_cases hr : f r = 0 <;> simp [hr]
  simp only [he, ite_pow, zero_pow (by decide : 2 ≠ 0), one_pow,
    ← sum_filter, sum_const, smul_eq_mul, mul_one] at h
  refine (Nat.add_le_add_right h _).trans ?_
  rw [← add_mul, add_comm, card_filter_add_card_filter_not (s := A) (p := fun r => f r = 0)]

/-- Open averaged collision estimate. Q counts ordered pairs of prime pairs
with congruent starting points, including the diagonal. The allowed error
is measured against the aggregate Q over all even shifts in the band. -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ L k : ℕ, ∀ M : ℕ, ∃ X m e t : ℕ,
    M ≤ X ∧ M ≤ m ∧ Real.log X ≤ L * (m : ℝ) ∧
    let W := ∏ p ∈ (primesLE (16*m)).erase e, p
    let D := (Finset.range (2*X+1)).filter fun d : ℕ =>
      0 < d ∧ 2 ∣ d ∧ a * Real.log X < d ∧ (d : ℝ) < b * Real.log X
    let A := fun d : ℕ => (Finset.range W).filter fun r =>
      r.Coprime W ∧ (r+d).Coprime W
    let f := fun d r : ℕ => ((Finset.Icc X (2*X)).filter fun p =>
      p ≡ r [MOD W] ∧ p.Prime ∧ (p+d).Prime).card
    let Q := fun d : ℕ => ∑ r ∈ A d, (f d r)^2
    W < X ∧ t^(k+2) ≤ W^k ∧
      (∑ d ∈ D, (A d).card * Q d) <
        (∑ d ∈ D, (∑ r ∈ A d, f d r)^2) + t * (∑ d ∈ D, Q d)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_limit_point_set_R2.H2 := by
  intro hfin hav a b ha hab
  obtain ⟨L,k,h⟩ := hav a b ha hab
  obtain ⟨C,hC⟩ := exists_nat_gt (b * L)
  refine ⟨C,k,?_⟩
  intro M
  obtain ⟨X,m,e,t,hX,hm,hlog,hrest⟩ := h M
  extract_lets W D A f Q at hrest
  obtain ⟨hw,ht,hs⟩ := hrest
  have good : ∃ d ∈ D, ((A d).filter fun r => f d r = 0).card < t := by
    by_contra! bad
    apply hs.not_ge
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d hd =>
      (Nat.add_le_add_left (Nat.mul_le_mul_right (Q d) (bad d hd)) _).trans (hfin (A d) (f d))
  obtain ⟨d,hd,hsmall⟩ := good
  obtain ⟨_,hdp,heven,hlo,hhi⟩ := Finset.mem_filter.mp hd
  have hlen : d ≤ C*m := by
    have hreal : (d : ℝ) ≤ C * (m : ℝ) := calc
      _ ≤ b * Real.log X := hhi.le
      _ ≤ b * (L * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog (ha.trans hab).le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC.le (by positivity)
    exact_mod_cast hreal
  refine ⟨X,m,e,d,hX,hm,hdp,heven,hlen,hlo,hhi,hw,?_⟩
  apply lt_of_le_of_lt _ ((Nat.pow_lt_pow_left hsmall (by omega : k+2 ≠ 0)).trans_le ht)
  apply Nat.pow_le_pow_left
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hrange,hr₁,hr₂,hmiss⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrange,hr₁,hr₂⟩, ?_⟩
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hpI,hpair⟩ := Finset.mem_filter.mp hp
  exact hmiss ⟨p,(Finset.mem_Icc.mp hpI).1,(Finset.mem_Icc.mp hpI).2,hpair⟩

end OMA.R_Erdos5_erdos_5_variants_limit_point_set_R2_H2_R1
