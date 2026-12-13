import OMAReductions.R_Erdos78_erdos_78_R3

namespace OMA.R_Erdos78_erdos_78_R3_H1_R1

open Filter Real ComplexityTheory Module
open scoped Classical
/-- Efficient greedy selection. A uniform vector hits any fixed small space
with probability at most 2^(-dim/2) ≤ N^(-2), so averaging gives a legal
move at every prefix. Computing such moves efficiently is the open part. -/
def H1 : Prop :=
  ∃ f : List Bool × ℕ → List Bool, IsPolyTime f ∧
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, m = 4 * (Nat.log 2 N + 1) →
    ∀ S : Finset (Submodule (ZMod 2) (Fin m → ZMod 2)),
    (∀ U, U ∈ S ↔ finrank (ZMod 2) U ≤ (m + 1) / 2) →
    ∀ k < N, (f (List.replicate N true, k)).length = m ∧
      let v := fun x : ℕ => fun i : Fin m =>
        if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0
      let w := fun U : Submodule (ZMod 2) (Fin m → ZMod 2) =>
        (N : ℝ) ^ (Set.ncard {x : ℕ | x < k ∧ v x ∈ U})
      (∑ U ∈ S, if v k ∈ U then w U else 0) * (N : ℝ)^2 ≤ ∑ U ∈ S, w U

/-- Each space has a basis padded with zeros to m vectors, so at most
2^(m^2) descriptions suffice. -/
def H2 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ m : ℕ, m = 4 * (Nat.log 2 N + 1) ∧
    ∃ S : Finset (Submodule (ZMod 2) (Fin m → ZMod 2)),
      (∀ U, U ∈ S ↔ finrank (ZMod 2) U ≤ (m + 1) / 2) ∧
      (S.card : ℝ) ≤ exp (C * log N ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R3.H1 := by
  rintro ⟨f, hf, hs⟩ ⟨C, hC, hc⟩
  refine ⟨C + 2, by positivity, f, hf, ?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hc, hl, eventually_ge_atTop 2] with N h b l hn
  have np : (0 : ℝ) < N := by positivity
  obtain ⟨m, hm, S, hS, bS⟩ := b
  specialize h m hm S hS
  let v := fun x : ℕ => fun i : Fin m =>
    if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0
  let hits := fun k : ℕ => fun U : Submodule (ZMod 2) (Fin m → ZMod 2) =>
    {x : ℕ | x < k ∧ v x ∈ U}
  let weight := fun k U => (N : ℝ) ^ (hits k U).ncard
  let mass := fun k => ∑ U ∈ S, weight k U
  have update (k : ℕ) (U : Submodule (ZMod 2) (Fin m → ZMod 2)) :
      weight (k+1) U = weight k U +
        (if v k ∈ U then weight k U else 0) * ((N : ℝ) - 1) := by
    by_cases h : v k ∈ U
    · have he : hits (k+1) U = insert k (hits k U) := by
        ext x
        simp only [hits, Set.mem_setOf_eq, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
        by_cases hx : x = k <;> simp [hx, h]
      have hf : (hits k U).Finite :=
        (Set.finite_Iio k).subset fun _ hx => hx.1
      rw [if_pos h]
      unfold weight
      rw [he, Set.ncard_insert_of_notMem (by simp [hits]) hf, pow_succ]
      ring
    · have he : hits (k+1) U = hits k U := by
        ext x
        simp only [hits, Set.mem_setOf_eq, Nat.lt_succ_iff_lt_or_eq]
        by_cases hx : x = k <;> simp [hx, h]
      simp [h, weight, he]
  
  have bound (k : ℕ) (hk : k ≤ N) :
      mass k ≤ exp (C * log N ^ 2 + k / (N : ℝ)) := by
    induction k with
    | zero => simpa [mass, weight, hits] using bS
    | succ k ih =>
      let A := ∑ U ∈ S, if v k ∈ U then weight k U else 0
      have ha : 0 ≤ A := by
        unfold A weight
        apply Finset.sum_nonneg
        intro U _
        split <;> positivity
      have hm : 0 ≤ mass k := by
        unfold mass weight
        exact Finset.sum_nonneg fun _ _ => by positivity
      have step : A * (N : ℝ)^2 ≤ mass k := (h k hk).2
      have inc : A * (N : ℝ) ≤ mass k / N := by
        rw [le_div_iff₀ np, mul_assoc, ← sq]
        exact step
      calc
        mass (k+1) = mass k + A * ((N : ℝ) - 1) := by
          simp only [mass, update, Finset.sum_add_distrib, A, Finset.sum_mul]
        _ ≤ mass k * (1 / (N : ℝ) + 1) := by
          rw [mul_add, ← mul_div_assoc, mul_one]
          linarith
        _ ≤ exp (C * log N ^ 2 + k / (N : ℝ)) * exp (1 / (N : ℝ)) :=
          mul_le_mul (ih (by omega)) (Real.add_one_le_exp _) (by positivity) (by positivity)
        _ = _ := by rw [← Real.exp_add, Nat.cast_succ, add_div, add_assoc]
  refine ⟨m, fun k hk => (h k hk).1, ?_⟩
  intro U hw
  have single : weight N U ≤ mass N :=
    Finset.single_le_sum (f := weight N) (fun _ _ => by unfold weight; positivity)
      ((hS U).mpr hw)
  change ((hits N U).ncard : ℝ) < (C + 2) * log N
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ log N by linarith)
  rw [← Real.exp_lt_exp, Real.exp_nat_mul, Real.exp_log np]
  apply lt_of_le_of_lt (single.trans (bound N le_rfl))
  rw [Real.exp_lt_exp, div_self np.ne']
  nlinarith [sq_nonneg (log N - 1)]

end OMA.R_Erdos78_erdos_78_R3_H1_R1
