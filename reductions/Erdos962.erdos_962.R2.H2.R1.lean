import OMAReductions.R_Erdos962_erdos_962_R2

/-!
A one-sided Laplace transform method for the smooth divisor count.
The Poisson model with mean M has centered transform exp ((t + exp (-t) - 1) M).
H3 allows a factor e in the aggregate comparison. Only one tilt is needed.
H2 asks for polynomial decay in j of harmonic smooth density, a Rankin-type
estimate. H1 follows from exp t ≥ 1 + t by taking reciprocals.
-/
namespace OMA.R_Erdos962_erdos_962_R2_H2_R1
open Finset Real
open scoped Classical

def H1 : Prop :=
  ∀ t : ℝ, 0 ≤ t → t + exp (-t) - 1 ≤ t^2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∃ J : ℕ, ∀ j ≥ J,
    let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
    let t := ((j:ℝ)+6) / Real.sqrt H
    ∀ a : ℕ, 2^j ≤ a*H → a*H ≤ 2^(j+1)+H →
      let S := (Icc (a+1) (2*(a+1))).filter
        (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
      t^2 * (∑ u ∈ S, (H:ℝ)/(u:ℝ)) ≤ 1

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∃ J : ℕ, ∀ j ≥ J,
    let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
    let t := ((j:ℝ)+6) / Real.sqrt H
    let A := (range (2^(j+1)+2)).filter
      (fun a : ℕ => 2^j ≤ a*H ∧ a*H ≤ 2^(j+1)+H)
    let S := fun a : ℕ => (Icc (a+1) (2*(a+1))).filter
      (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
    let M := fun a : ℕ => ∑ u ∈ S a, (H:ℝ)/(u:ℝ)
    let N := fun a : ℕ => ∑ u ∈ S a,
      ((((a*H+H)/u:ℕ):ℝ) - ((a*H/u:ℕ):ℝ))
    (∑ a ∈ A, exp (t * (M a - N a))) ≤
      ∑ a ∈ A, exp (1 + (t + exp (-t) - 1) * M a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos962_erdos_962_R2.H2 := by
  intro ht hd hc ε he hu
  obtain ⟨J,hJ⟩ := hd ε he hu
  obtain ⟨K,hK⟩ := hc ε he hu
  refine ⟨max J K, ?_⟩
  intro j hj
  let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
  let t := ((j:ℝ)+6) / Real.sqrt H
  let A := (range (2^(j+1)+2)).filter
    (fun a : ℕ => 2^j ≤ a*H ∧ a*H ≤ 2^(j+1)+H)
  let S := fun a : ℕ => (Icc (a+1) (2*(a+1))).filter
    (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
  let M := fun a : ℕ => ∑ u ∈ S a, (H:ℝ)/(u:ℝ)
  let N := fun a : ℕ => ∑ u ∈ S a,
    ((((a*H+H)/u:ℕ):ℝ) - ((a*H/u:ℕ):ℝ))
  have hp : 0 < H := by unfold H; positivity
  have tp : 0 < t := by unfold t; positivity
  have card : (A.card : ℝ) ≤ exp ((j:ℝ)+3) := by
    have h : A.card ≤ 2^(j+1)+2 :=
      (card_filter_le ..).trans (le_of_eq (card_range _))
    have g : A.card ≤ 2^(j+3) := by
      rw [show j+3 = j+1+2 by omega, pow_add]
      have : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
      omega
    calc
      _ ≤ (2:ℝ)^(j+3) := by exact_mod_cast g
      _ ≤ (exp 1)^(j+3) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  intro _width a lo hi _seeds
  change 2^j ≤ a*H at lo
  change a*H ≤ 2^(j+1)+H at hi
  have ha : a ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,lo,hi⟩
    by_contra! h
    have := Nat.mul_le_mul_right H h
    have h' := Nat.le_mul_of_pos_right (2^(j+1)) hp
    rw [add_mul] at this
    omega
  have small : exp (t * (M a - N a)) < exp ((j:ℝ)+6) := calc
    _ ≤ ∑ b ∈ A, exp (t * (M b - N b)) :=
      single_le_sum (fun b _ => (exp_pos _).le) ha
    _ ≤ ∑ b ∈ A, exp (1 + (t + exp (-t) - 1) * M b) :=
      hK j ((le_max_right J K).trans hj)
    _ ≤ ∑ _b ∈ A, exp 2 := by
      apply sum_le_sum
      intro b hb
      obtain ⟨l,r⟩ := (mem_filter.mp hb).2
      have d : t^2 * M b ≤ 1 := hJ j ((le_max_left J K).trans hj) b l r
      have m : 0 ≤ M b := by unfold M; positivity
      apply Real.exp_le_exp.mpr
      linarith only [d,mul_le_mul_of_nonneg_right (ht t tp.le) m]
    _ = (A.card:ℝ) * exp 2 := by simp
    _ ≤ exp ((j:ℝ)+3) * exp 2 := mul_le_mul_of_nonneg_right card (exp_pos _).le
    _ < _ := by rw [← Real.exp_add, Real.exp_lt_exp]; linarith
  have bound : M a - N a < Real.sqrt H := by
    apply lt_of_mul_lt_mul_left _ tp.le
    rw [show t * Real.sqrt H = (j:ℝ)+6 from div_mul_cancel₀ _ (by positivity)]
    exact Real.exp_lt_exp.mp small
  refine lt_of_eq_of_lt ?_ bound
  unfold M N
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u h
  have l : a+1 ≤ u := (mem_Icc.mp (mem_filter.mp h).1).1
  have up : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have x : ((a*H%u:ℕ):ℝ)+(u:ℝ)*(a*H/u:ℕ) = ((a*H:ℕ):ℝ) := by
    exact_mod_cast Nat.mod_add_div (a*H) u
  have y : (((a*H+H)%u:ℕ):ℝ)+(u:ℝ)*((a*H+H)/u:ℕ) = ((a*H:ℕ):ℝ)+H := by
    exact_mod_cast Nat.mod_add_div (a*H+H) u
  change (((((a*H+H)%u:ℕ):ℝ) - ((a*H%u:ℕ):ℝ))/(u:ℝ)) = _
  field_simp
  linarith only [x,y]

end OMA.R_Erdos962_erdos_962_R2_H2_R1
