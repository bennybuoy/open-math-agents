import OMAReductions.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1

namespace OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R2

open Finset Filter

/-- Uniform upper-bound sieve estimate for close prime pairs.
The normalization mass n is asymptotic to half the squared logarithm. -/
def H1 : Prop :=
  let w (d : ℕ) : ℝ := (harmonic d : ℝ) / d
  let mass (n : ℕ) : ℝ := ∑ i ∈ range n, w (i+1)
  let P (n : ℕ) := (range n).filter Nat.Prime
  let pairs (n t : ℕ) : ℝ :=
    ∑ p ∈ P n, ∑ q ∈ (P n).erase p, if Nat.dist p q ≤ t then (1:ℝ) else 0
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ t : ℕ, t ≤ n → pairs n t ≤ C * (n / mass n) * t

/-- Sharp averaged pair estimate above a cutoff of arbitrarily small
relative kernel mass. Only unweighted counts are required. -/
def H2 : Prop :=
  let w (d : ℕ) : ℝ := (harmonic d : ℝ) / d
  let mass (n : ℕ) : ℝ := ∑ i ∈ range n, w (i+1)
  let P (n : ℕ) := (range n).filter Nat.Prime
  let pairs (n t : ℕ) : ℝ :=
    ∑ p ∈ P n, ∑ q ∈ (P n).erase p, if Nat.dist p q ≤ t then (1:ℝ) else 0
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  ∃ m : ℕ, m ≤ n ∧ mass m ≤ δ * mass n ∧
    ∀ t : ℕ, m < t → t ≤ n → pairs n t ≤ (1+δ) * (n / mass n) * t

lemma wpos (w : ℕ → ℝ) (hw : ∀ d : ℕ, w d = (harmonic d : ℝ) / d) (i : ℕ) : 0 < w (i+1) := by
  rw [hw]
  have h := harmonic_pos (Nat.succ_ne_zero i)
  positivity

lemma diff_nonneg (w : ℕ → ℝ) (hw : ∀ d : ℕ, w d = (harmonic d : ℝ) / d) (i : ℕ) : 0 ≤ w (i+1) - w (i+2) := by
  have h : (1:ℝ) ≤ harmonic (i+1) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rw [sum_range_succ']
    simpa using (show 0 ≤ ∑ j ∈ range i, (((j+1+1:ℕ):ℝ))⁻¹ from
      sum_nonneg fun _ _ => by positivity)
  rw [hw,hw]
  apply sub_nonneg.mpr
  rw [harmonic_succ (i+1),Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have b : ((i:ℝ)+1+1)⁻¹ * (i+1) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  linarith

lemma layer (w : ℕ → ℝ) (d n : ℕ) (hd : 0 < d) :
    (∑ i ∈ range n, (if d ≤ i+1 then (1:ℝ) else 0) * (w (i+1) - w (i+2))) =
      if d ≤ n then w d - w (n+1) else 0 := by
  induction n with
  | zero => simp [Nat.not_le.mpr hd]
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : d ≤ n
    · rw [if_pos h,if_pos (show d ≤ n+1 by omega),if_pos (show d ≤ n+1 by omega)]
      ring
    · rw [if_neg h]
      by_cases k : d ≤ n+1
      · have : d = n+1 := by omega
        subst d
        simp
      · simp [k]

lemma integrate_sum {α : Type} (n : ℕ) (w : ℕ → ℝ) (I : (ℕ → ℝ) → ℝ)
    (hI : ∀ A : ℕ → ℝ, I A = A n * w (n+1) +
      ∑ i ∈ range n, A (i+1) * (w (i+1) - w (i+2))) (s : Finset α) (A : α → ℕ → ℝ) :
    I (fun t => ∑ a ∈ s, A a t) = ∑ a ∈ s, I (A a) := by
  simp only [hI,sum_mul,sum_add_distrib]
  rw [sum_comm (s := range n)]

lemma single (d n : ℕ) (w : ℕ → ℝ) (I : (ℕ → ℝ) → ℝ)
    (hI : ∀ A : ℕ → ℝ, I A = A n * w (n+1) +
      ∑ i ∈ range n, A (i+1) * (w (i+1) - w (i+2))) (hd : 0 < d) (hn : d ≤ n) :
    I (fun t => if d ≤ t then 1 else 0) = w d := by
  rw [hI]
  rw [layer w d n hd,if_pos hn,if_pos hn]
  ring

lemma model (n m : ℕ) (w : ℕ → ℝ) (I : (ℕ → ℝ) → ℝ)
    (hI : ∀ A : ℕ → ℝ, I A = A n * w (n+1) +
      ∑ i ∈ range n, A (i+1) * (w (i+1) - w (i+2))) (hm : m ≤ n) :
    I (fun t => (↑(min m t) : ℝ)) = ∑ i ∈ range m, w (i+1) := by
  have e (t : ℕ) : (↑(min m t) : ℝ) =
      ∑ j ∈ range m, if j+1 ≤ t then (1:ℝ) else 0 := by
    rw [← sum_filter,show (range m).filter (fun j => j+1 ≤ t) = range (min m t) by
      ext j; simp]
    simp
  simp_rw [e]
  rw [integrate_sum n w I hI _ (fun j t => if j+1 ≤ t then 1 else 0)]
  exact sum_congr rfl fun j hj => single (j+1) n w I hI (by omega) (le_trans (mem_range.mp hj) hm)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1.H2 := by
  let w (d : ℕ) : ℝ := (harmonic d : ℝ) / d
  let mass (n : ℕ) : ℝ := ∑ i ∈ range n, w (i+1)
  let P (n : ℕ) := (range n).filter Nat.Prime
  let pairs (n t : ℕ) : ℝ :=
    ∑ p ∈ P n, ∑ q ∈ (P n).erase p, if Nat.dist p q ≤ t then (1:ℝ) else 0
  rintro ⟨C,hC,h⟩ sharp ε he
  let δ := ε / (1+C)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h, sharp δ hd, eventually_gt_atTop 0] with n hn hs hn0
  obtain ⟨m,hm,hsmall,hl⟩ := hs
  let I (A : ℕ → ℝ) := A n * w (n+1) +
      ∑ i ∈ range n, A (i+1) * (w (i+1) - w (i+2))
  have hI (A : ℕ → ℝ) : I A = A n * w (n+1) +
      ∑ i ∈ range n, A (i+1) * (w (i+1) - w (i+2)) := rfl
  have eq : I (pairs n) = ∑ p ∈ P n, ∑ q ∈ (P n).erase p, w (Nat.dist p q) := by
    unfold pairs
    rw [integrate_sum n w I hI _ (fun p t =>
      ∑ q ∈ (P n).erase p, if Nat.dist p q ≤ t then 1 else 0)]
    refine sum_congr rfl fun p hp => ?_
    rw [integrate_sum n w I hI _ (fun q t => if Nat.dist p q ≤ t then 1 else 0)]
    refine sum_congr rfl fun q hq => ?_
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have hq' := mem_range.mp (mem_filter.mp (mem_erase.mp hq).2).1
    have ne := (mem_erase.mp hq).1
    apply single _ n w I hI <;> unfold Nat.dist <;> omega
  change (∑ p ∈ P n, ∑ q ∈ (P n).erase p, w (Nat.dist p q)) ≤ _
  rw [← eq]
  have pos : 0 < mass n := sum_pos (fun i _ => wpos w (fun _ => rfl) i)
    (nonempty_range_iff.mpr hn0.ne')
  let a : ℝ := (1+δ) * (n / mass n)
  let b : ℝ := C * (n / mass n)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let F (k t : ℕ) : ℝ := ↑(min k t)
  have bound (t : ℕ) (ht : t ≤ n) : pairs n t ≤ a * F n t + b * F m t := by
    unfold F
    rw [min_eq_right ht]
    rcases le_or_gt t m with ht'|ht'
    · rw [min_eq_right ht']
      exact (hn t ht).trans (le_add_of_nonneg_left (by positivity))
    · exact (hl t ht' ht).trans (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ I (fun t => a * F n t + b * F m t) := by
      unfold I
      exact add_le_add (mul_le_mul_of_nonneg_right (bound n le_rfl)
        (wpos w (fun _ => rfl) n).le) (sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (bound _ (mem_range.mp hi))
            (diff_nonneg w (fun _ => rfl) i))
    _ = a * I (F n) + b * I (F m) := by
      simp only [hI,add_mul,mul_add,← mul_assoc,sum_add_distrib,mul_sum]
      ring
    _ = a * mass n + b * mass m := by
      rw [show I (F n) = mass n from model n n w I hI le_rfl,
        show I (F m) = mass m from model n m w I hI hm]
    _ ≤ a * mass n + b * (δ * mass n) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall hb)
    _ = (1+ε)*n := by
      unfold a b δ
      field_simp
      ring

end OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R2
