import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R1

open Filter Real ComplexityTheory

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1

/-- One-bit extraction on flat subsources of two independent uniform sets
of exactly the specified size in the m-bit cube. -/
def H1 : Prop :=
  ∃ d > (0 : ℝ), ∃ F : ℕ × ℕ × ℕ → Bool, IsPolyTime F ∧
    ∀ᶠ m : ℕ in atTop, ∀ X Y : Finset ℕ,
      (∀ x ∈ X, x < 2 ^ m) → (∀ y ∈ Y, y < 2 ^ m) →
      X.card = ⌈(2 : ℝ) ^ (log m) ^ d⌉₊ →
      Y.card = ⌈(2 : ℝ) ^ (log m) ^ d⌉₊ →
      ∃ S ⊆ X, ∃ T ⊆ Y, m < S.card ∧ m < T.card ∧
        ∀ b : Bool, S.card * T.card ≤
          4 * ((S ×ˢ T).filter (fun p => F (m, p.1, p.2) = b)).card

/-- Computing the bit length of the first argument before a query. -/
def H2 : Prop :=
  ∀ F : ℕ × ℕ × ℕ → Bool, IsPolyTime F →
    IsPolyTime (fun p : ℕ × ℕ × ℕ => F (Nat.size p.1, p.2))

lemma size_limit : Tendsto Nat.size atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k : ℕ)] with n hn
  exact (Nat.lt_size.mpr hn).le

lemma threshold (d : ℝ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      ⌈(2 : ℝ) ^ (log (Nat.size n)) ^ d⌉₊ ≤
        ⌈(2 : ℝ) ^ (log (log n)) ^ (2 * d)⌉₊ := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 3)] with n hn hlog ht
  change 3 ≤ log (log n) at ht
  have hs : 0 < Nat.size n := Nat.size_pos.mpr hn
  have hp : (2 : ℝ) ^ (Nat.size n - 1) ≤ n := by
    exact_mod_cast (Nat.lt_size.mp (show Nat.size n - 1 < Nat.size n by omega))
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Nat.cast_sub hs, Nat.cast_one] at h
  have hsize : (1 : ℝ) ≤ Nat.size n := by exact_mod_cast hs
  have hub : (Nat.size n : ℝ) ≤ 4 * log n := by
    nlinarith [Real.log_two_gt_d9]
  have hll : log (Nat.size n) ≤ (log (log n)) ^ (2 : ℝ) := by
    refine (Real.log_le_log (by positivity) hub).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith : log n ≠ 0), Real.rpow_two]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply Nat.ceil_mono
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.rpow_mul (by linarith : 0 ≤ log (log n))]
  exact Real.rpow_le_rpow (Real.log_nonneg hsize) hll hd.le

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_cohen_R1.H1 := by
  rintro ⟨d, hd, F, hF, he⟩ hadapt
  refine ⟨2 * d, by positivity, _, hadapt F hF, ?_⟩
  filter_upwards [size_limit.eventually he, threshold d hd] with n hex hk
  intro A B hA hB b
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have bound (U : Finset (Fin n)) : ∀ x ∈ U.map e, x < 2 ^ Nat.size n := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.isLt.trans (Nat.lt_size_self n)
  obtain ⟨X, hX, cx⟩ := Finset.exists_subset_card_eq
    (s := A.map e) (by rw [Finset.card_map]; exact hk.trans hA :
      ⌈(2 : ℝ) ^ (log (Nat.size n)) ^ d⌉₊ ≤ (A.map e).card)
  obtain ⟨Y, hY, cy⟩ := Finset.exists_subset_card_eq
    (s := B.map e) (by rw [Finset.card_map]; exact hk.trans hB :
      ⌈(2 : ℝ) ^ (log (Nat.size n)) ^ d⌉₊ ≤ (B.map e).card)
  obtain ⟨S, hS, T, hT, ns, nt, hb⟩ := hex X Y
    (fun x hx => bound A x (hX hx)) (fun y hy => bound B y (hY hy)) cx cy
  have pos := (Nat.mul_pos (Nat.zero_lt_of_lt ns) (Nat.zero_lt_of_lt nt)).trans_le (hb b)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨hp', heq⟩ := Finset.mem_filter.mp hp
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hp'
  obtain ⟨u, hu, eu⟩ := Finset.mem_map.mp (hX (hS hs))
  obtain ⟨v, hv, ev⟩ := Finset.mem_map.mp (hY (hT ht))
  refine ⟨u, hu, v, hv, ?_⟩
  change F (Nat.size n, e u, e v) = b
  rw [eu, ev]
  exact heq

end OMA.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1
