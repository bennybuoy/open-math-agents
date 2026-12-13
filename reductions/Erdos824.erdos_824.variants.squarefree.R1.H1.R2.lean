import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R1

namespace OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R2

open Finset

/-- Harmonic mass of smooth integers in the top power interval. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
    2 * y ^ (1 - ε) * Real.log y ≤ ∑ d ∈ ((Icc 1 ⌊y⌋₊).filter fun (d : ℕ) => y ≤ (d : ℝ) * y ^ δ ∧ ∀ q ∈ d.primeFactors, (q : ℝ) ≤ y ^ δ), y / (d : ℝ)

/-- One-sided average distribution in the class -1 over smooth moduli.
The benchmark uses d in place of the smaller Euler totient. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
    (∑ d ∈ ((Icc 1 ⌊y⌋₊).filter fun (d : ℕ) => y ≤ (d : ℝ) * y ^ δ ∧ ∀ q ∈ d.primeFactors, (q : ℝ) ≤ y ^ δ), (y / (d : ℝ) - ((((Iic ⌊y⌋₊).filter fun (p : ℕ) => p.Prime ∧ ((p + 1 : ℕ) : ℝ) ≤ y).filter fun (p : ℕ) => d ∣ p + 1).card : ℝ) * Real.log y)) ≤
      y ^ (1 - ε) * Real.log y

/-- Uniform subpower bound for the divisor function. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
    ∀ n : ℕ, (n : ℝ) ≤ 5*y + 1 → (n.divisors.card : ℝ) ≤ y ^ ε

lemma smooth {y δ : ℝ} {p d : ℕ} (hp : p ∈ ((Iic ⌊y⌋₊).filter fun (p : ℕ) => p.Prime ∧ ((p + 1 : ℕ) : ℝ) ≤ y))
    (hd : d ∈ ((Icc 1 ⌊y⌋₊).filter fun (d : ℕ) => y ≤ (d : ℝ) * y ^ δ ∧ ∀ q ∈ d.primeFactors, (q : ℝ) ≤ y ^ δ)) (h : d ∣ p + 1) :
    ∀ q ∈ (p+1).primeFactors, (q : ℝ) ≤ y ^ δ := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨hi, hy, hs⟩ := mem_filter.mp hd
  have hd0 : 0 < d := (mem_Icc.mp hi).1
  have had : ((p + 1 : ℕ) : ℝ) ≤ y := (mem_filter.mp hp).2.2
  rw [ha, Nat.cast_mul] at had
  have ha' := le_of_mul_le_mul_left (had.trans hy) (by exact_mod_cast hd0 : (0:ℝ) < d)
  intro q hq
  obtain ⟨hq', hdv, _⟩ := Nat.mem_primeFactors.mp hq
  rw [ha] at hdv
  rcases hq'.dvd_mul.mp hdv with hqd | hqa
  · exact hs q (Nat.mem_primeFactors.mpr ⟨hq', hqd, hd0.ne'⟩)
  · have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at ha)
    exact le_trans (by exact_mod_cast Nat.le_of_dvd ha0 hqa : (q : ℝ) ≤ a) ha'

theorem main : H1 → H2 → H3 → OMA.R_Erdos824_erdos_824_variants_squarefree_R1.H1 := by
  intro mass dist tau δ hδ hδ' η hη
  have he : 0 < η / 2 := by positivity
  obtain ⟨A, hA⟩ := mass δ hδ hδ' _ he
  obtain ⟨B, hB⟩ := dist δ hδ hδ' _ he
  obtain ⟨C, hC⟩ := tau _ he
  refine ⟨max (max A B) (max C 2), fun y hy => ?_⟩
  simp only [max_le_iff] at hy
  have hy1 : 1 < y := by linarith [hy.2.2]
  have hy0 : 0 < y := by linarith
  let M := ((Icc 1 ⌊y⌋₊).filter fun (d : ℕ) => y ≤ (d : ℝ) * y ^ δ ∧ ∀ q ∈ d.primeFactors, (q : ℝ) ≤ y ^ δ)
  let P := ((Iic ⌊y⌋₊).filter fun (p : ℕ) => p.Prime ∧ ((p + 1 : ℕ) : ℝ) ≤ y)
  let hits := fun d : ℕ => ((P.filter fun (p : ℕ) => d ∣ p + 1).card : ℝ)
  have low : y ^ (1 - η / 2) ≤ ∑ d ∈ M, hits d := by
    apply le_of_mul_le_mul_right _ (Real.log_pos hy1)
    have hb := hB y hy.1.2
    rw [sum_sub_distrib, ← sum_mul] at hb
    unfold hits P M
    linarith [hA y hy.1.1]
  let R : ℕ → Prop := fun p => p.Prime ∧ ∀ q ∈ (p+1).primeFactors, ((q:ℕ):ℝ) ≤ y ^ δ
  letI : DecidablePred R := fun p => by unfold R; infer_instance
  let S := (Finset.Iic ⌊5*y⌋₊).filter R
  let F := ((M) ×ˢ (P)).filter fun e => e.1 ∣ e.2 + 1
  have count : (∑ d ∈ M, hits d) = (F.card : ℝ) := by
    simp only [hits, F, ← Nat.cast_sum]
    apply congrArg (Nat.cast : ℕ → ℝ)
    simp only [Finset.card_filter, sum_product]
  have sub : F ⊆ S.biUnion (fun p => (p+1).divisors ×ˢ ({p} : Finset ℕ)) := by
    rintro ⟨d,p⟩ h
    obtain ⟨hpair, hdv⟩ := mem_filter.mp h
    obtain ⟨hd,hp⟩ := mem_product.mp hpair
    obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
    have hi' : p ≤ ⌊5*y⌋₊ := (mem_Iic.mp hi).trans (Nat.floor_mono (by linarith))
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Iic.mpr hi', hpr, smooth hp hd hdv⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, by omega⟩, mem_singleton_self p⟩⟩
  have upper : (F.card : ℝ) ≤ (S.card : ℝ) * y ^ (η / 2) := by
    have hc := (card_le_card sub).trans card_biUnion_le
    simp only [card_product, card_singleton, mul_one] at hc
    refine le_trans (Nat.cast_le.mpr hc) ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _p ∈ S, y ^ (η / 2) := by
        apply sum_le_sum
        intro p hp
        apply hC y hy.2.1
        have h := (mem_Iic.mp (mem_filter.mp hp).1)
        push_cast
        exact add_le_add (Nat.le_floor_iff (by positivity) |>.mp h) le_rfl
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hy0 (η / 2))
  rw [← Real.rpow_add hy0, show 1 - η + η / 2 = 1 - η / 2 by ring]
  exact low.trans (count.le.trans upper)

end OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R2
