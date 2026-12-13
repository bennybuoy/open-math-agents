import OMAReductions.R_Erdos417_erdos_417_parts_i_R2

namespace OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R2
open Nat Set Filter
open scoped Topology Classical

/-- Adjoining all multiples of four in the value range gives a monotone count. -/
def H1 : Prop :=
  let seen (x : ℝ) : Set ℕ := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let four (x : ℝ) : Set ℕ := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v}
  let D (x : ℝ) : ℝ := (seen x).ncard
  let U (x : ℝ) : ℝ := (four x ∪ seen x).ncard
  Monotone U ∧ Monotone D ∧ ∀ x : ℝ, 1 ≤ x →
    0 < D x ∧ U x = ((four x \ seen x).ncard : ℝ) + D x

/-- Small relative increases of the input cause small relative growth in D. -/
def H2 : Prop :=
  let seen (x : ℝ) : Set ℕ := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let D (x : ℝ) : ℝ := (seen x).ncard
  ∀ t : ℝ, 1 < t → ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop, D (x+d*x) ≤ t * D x

/-- Cesàro convergence of the augmented count divided by the observed count. -/
def H3 : Prop :=
  let seen (x : ℝ) : Set ℕ := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let four (x : ℝ) : Set ℕ := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v}
  let D (x : ℝ) : ℝ := (seen x).ncard
  let U (x : ℝ) : ℝ := (four x ∪ seen x).ncard
  let R (x : ℝ) : ℝ := U x / D x
  let avg (d x : ℝ) : ℝ :=
    (∑ i ∈ Finset.range (⌊d*x⌋₊ + 1), R (x+i)) / (↑(⌊d*x⌋₊ + 1 : ℕ) : ℝ)
  ∃ c : ℝ, ∀ d : ℝ, 0 < d → Tendsto (avg d) atTop (𝓝 c)

theorem counting : H1 := by
  let seen (x : ℝ) : Set ℕ := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let four (x : ℝ) : Set ℕ := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v}
  let D (x : ℝ) : ℝ := (seen x).ncard
  let U (x : ℝ) : ℝ := (four x ∪ seen x).ncard
  have fin (x : ℝ) : (four x ∪ seen x).Finite := by
    apply (finite_Iic ⌊x⌋₊).subset
    rintro v (h | ⟨m,⟨_,hm⟩,rfl⟩)
    · exact Nat.le_floor h.2.1
    · exact (totient_le m).trans (Nat.le_floor hm)
  have sub {x y : ℝ} (h : x ≤ y) : seen x ⊆ seen y := by
    rintro v ⟨m,⟨hm,hx⟩,rfl⟩
    exact ⟨m,⟨hm,hx.trans h⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro x y h
    apply Nat.cast_le.mpr
    apply ncard_le_ncard _ (fin y)
    exact union_subset_union (fun v hv ↦ ⟨hv.1,hv.2.1.trans h,hv.2.2⟩) (sub h)
  · intro x y h
    exact Nat.cast_le.mpr (ncard_le_ncard (sub h) ((fin y).subset subset_union_right))
  · intro x hx
    constructor
    · dsimp only [D]
      exact_mod_cast (ncard_pos ((fin x).subset subset_union_right)).mpr
        (show (seen x).Nonempty from ⟨totient 1,1,⟨by decide,by simpa using hx⟩,rfl⟩)
    · have h := ncard_sdiff_add_ncard_of_subset
        (show seen x ⊆ four x ∪ seen x from subset_union_right) (fin x)
      rw [union_sdiff_right] at h
      dsimp only [U,D]
      exact_mod_cast h.symm

theorem main : H1 → H2 → H3 → OMA.R_Erdos417_erdos_417_parts_i_R2.H2 := by
  let seen (x : ℝ) : Set ℕ := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let four (x : ℝ) : Set ℕ := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v}
  let D (x : ℝ) : ℝ := (seen x).ncard
  let U (x : ℝ) : ℝ := (four x ∪ seen x).ncard
  let R (x : ℝ) : ℝ := U x / D x
  let avg (d x : ℝ) : ℝ :=
    (∑ i ∈ Finset.range (⌊d*x⌋₊ + 1), R (x+i)) / (↑(⌊d*x⌋₊ + 1 : ℕ) : ℝ)
  intro h₁ h₂ h₃
  obtain ⟨mu,md,idn⟩ := h₁
  obtain ⟨c,hc⟩ := h₃
  have bounds (t : ℝ) (ht : 1 < t) :
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
        R x ≤ t * avg d x ∧ avg d x ≤ t * R (x+d*x) := by
    obtain ⟨d,hd,hdx⟩ := h₂ t ht
    refine ⟨d,hd,?_⟩
    filter_upwards [hdx,eventually_ge_atTop (1:ℝ)] with x hx h
    have hp : 0 < D x := (idn x h).1
    have cmp (a b : ℝ) (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ x+d*x) :
        R a ≤ t * R b := by
      have pa := hp.trans_le (md ha)
      have pb := pa.trans_le (md hab)
      have db : D b ≤ t * D a := (md hb).trans (hx.trans
        (mul_le_mul_of_nonneg_left (md ha) (by linarith)))
      dsimp only [R]
      rw [← mul_div_assoc, div_le_div_iff₀ pa pb]
      calc
        U a * D b ≤ U b * (t * D a) :=
          mul_le_mul (mu hab) db pb.le (by dsimp only [U]; positivity)
        _ = _ := by ring
    let n := ⌊d*x⌋₊ + 1
    have ix (i : ℕ) (hi : i ∈ Finset.range n) : x+(i:ℝ) ≤ x+d*x := by
      have hi' : i ≤ ⌊d*x⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact add_le_add_right ((Nat.cast_le.mpr hi').trans
        (Nat.floor_le (mul_nonneg hd.le (by linarith)))) _
    have pn : 0 < (n : ℝ) := by dsimp [n]; positivity
    change R x ≤ t * ((∑ i ∈ Finset.range n, R (x+i)) / (n:ℝ)) ∧
      (∑ i ∈ Finset.range n, R (x+i)) / (n:ℝ) ≤ _
    constructor
    · rw [← mul_div_assoc,le_div_iff₀ pn,Finset.mul_sum,mul_comm]
      have hs := Finset.sum_le_sum (s := Finset.range n) (fun i hi ↦
        cmp x (x+i) le_rfl (by simp) (ix i hi))
      simpa using hs
    · rw [div_le_iff₀ pn,mul_comm _ (n:ℝ)]
      have hs := Finset.sum_le_sum (s := Finset.range n) (fun i hi ↦
        cmp (x+i) (x+d*x) (by simp) (ix i hi) le_rfl)
      simpa using hs
  have lim : Tendsto R atTop (𝓝 c) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨t,ht,hta⟩ := exists_between (show (1:ℝ) < 1+(c-a)/(|a|+1) by
        have : 0 < c-a := by linarith
        exact lt_add_of_pos_right _ (by positivity))
      have ta : t*a < c := by
        have e := (lt_div_iff₀ (show 0 < |a|+1 by positivity)).mp
          (show t-1 < (c-a)/(|a|+1) by linarith)
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self a) (sub_nonneg.mpr ht.le)]
      obtain ⟨d,hd,hb⟩ := bounds t ht
      have ev := ((hc d hd).eventually (lt_mem_nhds ta)).and hb
      rw [eventually_atTop] at ev
      obtain ⟨b,hb'⟩ := ev
      filter_upwards [eventually_ge_atTop (b*(1+d))] with x hx
      have p : 0 < 1+d := by linarith
      obtain ⟨hlo,_,hhi⟩ := hb' (x/(1+d)) ((le_div_iff₀ p).mpr hx)
      rw [show x/(1+d)+d*(x/(1+d)) = x by field_simp] at hhi
      exact lt_of_mul_lt_mul_left (hlo.trans_le hhi) (by linarith : 0 ≤ t)
    · intro a ha
      obtain ⟨t,ht,hta⟩ := exists_between (show (1:ℝ) < 1+(a-c)/(|c|+1) by
        have : 0 < a-c := by linarith
        exact lt_add_of_pos_right _ (by positivity))
      have tc : t*c < a := by
        have e := (lt_div_iff₀ (show 0 < |c|+1 by positivity)).mp
          (show t-1 < (a-c)/(|c|+1) by linarith)
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) (sub_nonneg.mpr ht.le)]
      obtain ⟨d,hd,hb⟩ := bounds t ht
      filter_upwards [hb, ((hc d hd).const_mul t).eventually (gt_mem_nhds tc)] with x hx hh
      exact hx.1.trans_lt hh
  refine ⟨c-1, (lim.sub_const 1).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have he : four x \ seen x =
      ({v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x} \ seen x) ∩ {v | 4 ∣ v} := by
    ext v
    simp only [four,Set.mem_sdiff,mem_setOf_eq,mem_inter_iff]
    tauto
  change U x / D x - 1 = _
  have eq : U x = ((four x \ seen x).ncard : ℝ) + D x := (idn x hx).2
  rw [eq,add_div,div_self (show 0 < D x from (idn x hx).1).ne',add_sub_cancel_right,he]

end OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R2
