import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1

open Set Erdos424

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R2

/-- A finite bound for the error of a forward rectangle. -/
def H1 : Prop :=
  let count := fun n : ℕ => (((generatedSet ∩ {a : ℕ | a % 3 = 2}) ∩ Iio n).ncard : ℝ)
  let area := fun n : ℕ => ∑ i ∈ Finset.range n, count i
  ∀ n d : ℕ, d * count n ≤ area (n+d) - area n ∧
    area (n+d) - area n ≤ d * count n + (d : ℝ)^2

/-- Quadratic main term for the integrated count. Each qualifying integer
a below n contributes weight n-1-a, vanishing at the upper boundary. -/
def H2 : Prop :=
  let count := fun n : ℕ => (((generatedSet ∩ {a : ℕ | a % 3 = 2}) ∩ Iio n).ncard : ℝ)
  let area := fun n : ℕ => ∑ i ∈ Finset.range n, count i
  ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N,
    |area n - c * (n : ℝ)^2| ≤ η * (n : ℝ)^2

section Proof

theorem rectangle : H1 := by
  let count := fun n : ℕ => (((generatedSet ∩ {a : ℕ | a % 3 = 2}) ∩ Iio n).ncard : ℝ)
  let area := fun n : ℕ => ∑ i ∈ Finset.range n, count i
  intro n d
  change d * count n ≤ area (n+d) - area n ∧ area (n+d) - area n ≤ d * count n + (d : ℝ)^2
  let S := generatedSet ∩ {a : ℕ | a % 3 = 2}
  have step (i : ℕ) : count i ≤ count (i+1) ∧ count (i+1) ≤ count i + 1 := by
    have hf : (S ∩ Iio i).Finite := (finite_Iio i).subset inter_subset_right
    have l : (S ∩ Iio i).ncard ≤ (S ∩ Iio (i+1)).ncard :=
      ncard_le_ncard (inter_subset_inter_right _ (Iio_subset_Iio (Nat.le_succ i)))
        ((finite_Iio _).subset inter_subset_right)
    have u : (S ∩ Iio (i+1)).ncard ≤ (S ∩ Iio i).ncard + 1 := by
      refine le_trans (ncard_le_ncard ?_ (hf.insert i)) (ncard_insert_le _ _)
      rintro x ⟨hx, h⟩
      change x < i+1 at h
      exact (Nat.lt_succ_iff.mp h).eq_or_lt.imp_right (fun h' => ⟨hx,h'⟩)
    dsimp only [count]
    exact_mod_cast And.intro l u
  have bounds (j : ℕ) : count n ≤ count (n+j) ∧ count (n+j) ≤ count n + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      constructor <;> linarith [step (n+j)]
  induction d with
  | zero => simp
  | succ d ih =>
    have ha : area (n+d+1) = area (n+d) + count (n+d) := Finset.sum_range_succ _ _
    rw [← Nat.add_assoc, ha, Nat.cast_succ]
    constructor <;> linarith only [ih.1,ih.2,(bounds d).1,(bounds d).2, Nat.cast_nonneg (α := ℝ) d]

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1.H3 := by
  let count := fun n : ℕ => (((generatedSet ∩ {a : ℕ | a % 3 = 2}) ∩ Iio n).ncard : ℝ)
  rintro hr ⟨c,hc,hc1,h⟩ ε he
  let t := min (ε/20) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1/2 := min_le_right _ _
  have htε : t ≤ ε/20 := min_le_left _ _
  obtain ⟨N,hN⟩ := h (t^2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/t)
  have close (n : ℕ) (hn : max N K ≤ n) :
      |(generatedSet ∩ {a | a%3=2}).partialDensity univ n - 2*c| < ε/2 := by
    have hnN := (max_le_iff.mp hn).1
    have hnK := (max_le_iff.mp hn).2
    have hnt : 1 < (n : ℝ)*t := (div_lt_iff₀ ht).mp
      (hK.trans_le (by exact_mod_cast hnK))
    have hn0 : 0 < (n : ℝ) := by by_contra! hh; nlinarith
    let d := ⌈(n : ℝ)*t⌉₊
    have hd : (n : ℝ)*t ≤ d := Nat.le_ceil _
    have hd2 : (d : ℝ) ≤ 2*(n : ℝ)*t := by
      have hu : (d : ℝ) < (n : ℝ)*t + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hd0 : 0 < (d : ℝ) := by linarith
    have hdn : (d : ℝ) ≤ n := by nlinarith
    have e₁ := abs_le.mp (hN n hnN)
    have e₂ := abs_le.mp (hN (n+d) (by omega))
    rw [Nat.cast_add] at e₂
    have err : t^2 * ((n : ℝ)+d)^2 ≤ 4 * t^2 * (n : ℝ)^2 := by
      have hs : ((n : ℝ)+d)^2 ≤ (2*(n : ℝ))^2 := by gcongr; linarith
      nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
    have small : t^2 * (n : ℝ)^2 ≤ t * n * d := by
      nlinarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ t*(n : ℝ))]
    have sq : (d : ℝ)^2 ≤ 2*t*n*d := by
      nlinarith only [mul_le_mul_of_nonneg_right hd2 hd0.le]
    have gap : 7*t*n*d < ε/2*n*d := by
      apply mul_lt_mul_of_pos_right _ hd0
      apply mul_lt_mul_of_pos_right _ hn0
      linarith
    have cd := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (d : ℝ))
    have cz := mul_nonneg hc (sq_nonneg (d : ℝ))
    simp only [Set.partialDensity, inter_univ, univ_inter, Set.ncard_Iio_nat]
    change |count n / n - 2*c| < ε/2
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn0, div_lt_iff₀ hn0]
    constructor <;> apply lt_of_mul_lt_mul_right _ hd0.le <;>
      nlinarith only [e₁.1,e₁.2,e₂.1,e₂.2,err,small,sq,gap,cd,cz,(hr n d).1,(hr n d).2]
  refine ⟨max N K, ?_⟩
  intro m hm n hn
  exact lt_of_le_of_lt (abs_sub_le _ (2*c) _) (by
    rw [abs_sub_comm (2*c)]
    linarith [close m hm,close n hn])

end Proof

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R2
