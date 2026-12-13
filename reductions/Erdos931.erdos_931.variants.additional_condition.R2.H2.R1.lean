import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R2

/-!
A gap principle for cross gcds suffices. If all cross gcds stay bounded,
every later entry is smooth. If one is comparable to the height, its reduced
ratio gives a line with bounded coefficients. Away from the upper boundary
its slope lies strictly between one and two, so at most one of three
consecutive later entries lies on that line with an earlier partner.
For the others a common prime divides a nonzero bounded determinant.
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R2_H2_R1

open Finset

private theorem line {u v H C : ℕ} (hu : 0 < u) (hv : u < v) (ht : v < 2*u)
    (hm : v ≤ H) (hc : H ≤ C * Nat.gcd u v) :
    ∃ a b : ℕ, b < a ∧ a < 2*b ∧ a ≤ C ∧ a*u = b*v := by
  let d := Nat.gcd u v
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hu
  obtain ⟨a, ha⟩ : d ∣ v := Nat.gcd_dvd_right _ _
  obtain ⟨b, hb⟩ : d ∣ u := Nat.gcd_dvd_left _ _
  refine ⟨a,b,?_,?_,?_,?_⟩
  · exact (mul_lt_mul_iff_right₀ hd).mp (by rwa [← hb, ← ha])
  · apply (mul_lt_mul_iff_right₀ hd).mp
    rw [← ha, mul_left_comm, ← hb]
    exact ht
  · apply (mul_le_mul_iff_right₀ hd).mp
    rw [← ha, mul_comm d]
    exact hm.trans hc
  · rw [ha,hb]; ring

/-- Spacing of integer points on a line of intermediate slope. -/
def H1 : Prop :=
  ∀ a b u v r s : ℕ, b < a → a < 2*b → r < s → s ≤ r+2 →
    a*u = b*r → a*v = b*s → False

theorem spacing : H1 := by
  intro a b u v r s h g hr hs hu hv
  have e : a * (v-u) = b * (s-r) := by rw [Nat.mul_sub, Nat.mul_sub, hu, hv]
  have t : s-r = 1 ∨ s-r = 2 := by omega
  rcases t with t | t <;> rw [t] at e <;>
    rcases show v-u = 0 ∨ v-u = 1 ∨ 2 ≤ v-u by omega with d | d | d
  all_goals first | rw [d] at e; omega | have := Nat.mul_le_mul_left a d; omega

/-- Finiteness of smooth pairs at distance one or two. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ r s : ℕ, 0 < r → r < s → s ≤ r+2 →
    (∀ p : ℕ, p.Prime → p ∣ r*s → p ≤ B) → r ≤ M

/-- The largest cross gcd cannot grow unboundedly while remaining
sublinear in the height. -/
def H3 : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k → ∃ C : ℕ, ∀ x y : ℕ,
    x+k ≤ y → y ≤ 2*(x+k) →
    (∏ i ∈ Icc 1 k, (x+i)).primeFactors = (∏ j ∈ Icc 1 l, (y+j)).primeFactors →
    (∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 l, Nat.gcd (x+i) (y+j) ≤ C) ∨
    ∃ i ∈ Icc 1 k, ∃ j ∈ Icc 1 l, y+l ≤ C * Nat.gcd (x+i) (y+j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos931_erdos_931_variants_additional_condition_R2.H2 := by
  intro space smooth gap k l hl hk
  obtain ⟨C,hC⟩ := gap k l hl hk
  let B := C + C*k + C*l
  obtain ⟨M,hM⟩ := smooth B
  refine ⟨M + 2*k + l, ?_⟩
  intro x y sep top eq
  by_cases near : 2*(x+k)-y ≤ M + 2*k + l
  · exact Or.inr near
  left
  have partner (j : ℕ) (hj : j ∈ Icc 1 l) (p : ℕ) (hp : p.Prime) (hd : p ∣ y+j) :
      ∃ i ∈ Icc 1 k, p ∣ x+i := by
    have pos : 0 < ∏ t ∈ Icc 1 l, (y+t) :=
      prod_pos fun t ht => by have := mem_Icc.mp ht; omega
    have h := Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (dvd_prod_of_mem (y+·) hj), pos.ne'⟩
    rw [← eq] at h
    exact (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors h)
  let good := fun j : ℕ => ∀ p : ℕ, p.Prime → p ∣ y+j → p ≤ B
  have finish (r s : ℕ) (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ 3)
      (gr : good r) (gs : good s) : y-(x+k) ≤ M + 2*k + l := by
    have := hM (y+r) (y+s) (by omega) (by omega) (by omega)
      (fun p hp hd => (hp.dvd_mul.mp hd).elim (gr p hp) (gs p hp))
    omega
  rcases hC x y sep top eq with small | ⟨i,hi,j,hj,big⟩
  · have allgood (j : ℕ) (hj : j ∈ Icc 1 l) : good j := by
      intro p hp hd
      obtain ⟨i,hi,di⟩ := partner j hj p hp hd
      have := mem_Icc.mp hi
      have h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (y+j) (show 0 < x+i by omega))
        (Nat.dvd_gcd di hd)
      exact (h.trans (small i hi j hj)).trans (by unfold B; omega)
    exact finish 1 2 le_rfl (by decide) (by decide)
      (allgood 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (allgood 2 (mem_Icc.mpr ⟨by decide, by omega⟩))
  have ir := mem_Icc.mp hi
  have jr := mem_Icc.mp hj
  obtain ⟨a,b,ba,ab,ac,e⟩ := line (by omega) (by omega) (by omega) (by omega) big
  have bad (r : ℕ) (hr : r ∈ Icc 1 l) (ng : ¬ good r) :
      ∃ u : ℕ, a*u = b*(y+r) := by
    unfold good at ng
    push Not at ng
    obtain ⟨p,hp,hd,gt⟩ := ng
    obtain ⟨t,ht,dt⟩ := partner r hr p hp hd
    refine ⟨x+t, ?_⟩
    have tr := mem_Icc.mp ht
    have rr := mem_Icc.mp hr
    have ai := Nat.mul_le_mul ac ir.2
    have at' := Nat.mul_le_mul ac tr.2
    have bj := Nat.mul_le_mul (ba.le.trans ac) jr.2
    have br := Nat.mul_le_mul (ba.le.trans ac) rr.2
    have du := dvd_mul_of_dvd_right dt a
    have dv := dvd_mul_of_dvd_right hd b
    simp only [Nat.mul_add] at e du dv ⊢
    unfold B at gt
    rcases lt_trichotomy (a*x+a*t) (b*y+b*r) with h|h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dv du)
      omega
    · exact h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub du dv)
      omega
  have pair (r s : ℕ) (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ 3) : good r ∨ good s := by
    by_contra! h
    obtain ⟨u,hu⟩ := bad r (mem_Icc.mpr ⟨hr,by omega⟩) h.1
    obtain ⟨v,hv⟩ := bad s (mem_Icc.mpr ⟨by omega,by omega⟩) h.2
    exact space a b u v (y+r) (y+s) ba ab (by omega) (by omega) hu hv
  by_cases g : good 1
  · rcases pair 2 3 (by decide) (by decide) le_rfl with h|h
    · exact finish 1 2 le_rfl (by decide) (by decide) g h
    · exact finish 1 3 le_rfl (by decide) le_rfl g h
  exact finish 2 3 (by decide) (by decide) le_rfl
    ((pair 1 2 le_rfl (by decide) (by decide)).resolve_left g)
    ((pair 1 3 le_rfl (by decide) le_rfl).resolve_left g)

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R2_H2_R1
