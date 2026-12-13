import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R3

open Filter
open scoped EuclideanGeometry Finset

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3_H2_R1

/-- Splitting an occupancy sum at a threshold controls the mass on the light side. -/
def H1 : Prop :=
  ∀ (D : Finset ℝ) (m : ℝ → ℕ) (t : ℝ),
    ∑ r ∈ D, (m r : ℝ) ≤ ((D.filter fun r => (m r : ℝ) ≤ t).card : ℝ) * t +
      ∑ r ∈ D.filter (fun r => t < (m r : ℝ)), (m r : ℝ)

lemma counting : H1 := by
  intro D m t
  rw [← Finset.sum_filter_add_sum_filter_not D (fun r => (m r : ℝ) ≤ t)]
  simp only [not_le]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _r ∈ D.filter (fun r => (m r : ℝ) ≤ t), t :=
      Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- When every pin has few light radii and at least half the points on
crowded circles, seek the sharp bound using only crowded circles. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    (∃ S : Finset ℝ², S ⊆ A ∧ Collinear ℝ (S : Set ℝ²) ∧ (n : ℝ).log.sqrt < (S.card : ℝ)) →
    (∀ S : Finset ℝ², S ⊆ A → Collinear ℝ (S : Set ℝ²) →
      (S.card : ℝ) ≤ (n : ℝ) / (n : ℝ).log.sqrt + 1) →
    let t := (n : ℝ).log.sqrt
    let D := fun x : ℝ² => (A.erase x).image (fun y => dist y x)
    let m := fun (x : ℝ²) (r : ℝ) => ((A.erase x).filter (fun y => dist y x = r)).card
    let B := fun x => (D x).filter (fun r => t < (m x r : ℝ))
    (∀ x ∈ A, (((D x).filter fun r => (m x r : ℝ) ≤ t).card : ℝ) < C * (n / t) ∧
      (n : ℝ) / 2 ≤ ∑ r ∈ B x, (m x r : ℝ)) →
    ∃ x ∈ A, C * (n / t) ≤ ((B x).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3.H2 := by
  classical
  intro count
  rintro ⟨C, hC, hc⟩
  refine ⟨min C (1 / 4), lt_min hC (by norm_num), ?_⟩
  filter_upwards [hc, eventually_ge_atTop (4 : ℕ)] with n hn hn4
  intro A ha hs hu
  let t := (n : ℝ).log.sqrt
  let D := fun x : ℝ² => (A.erase x).image (fun y => dist y x)
  let m := fun (x : ℝ²) (r : ℝ) => ((A.erase x).filter (fun y => dist y x = r)).card
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have ht : 0 < t := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  by_contra! hsmall
  have hsub (x : ℝ²) (hx : x ∈ A) (p : ℝ → Prop) [DecidablePred p] :
      (((D x).filter p).card : ℝ) < min C (1 / 4) * (n / t) := by
    have he : (D x).card = distinctDistancesFrom A x := by
      unfold distinctDistancesFrom
      congr 1
      ext z
      simp [D]
    apply lt_of_le_of_lt _ hsmall
    exact_mod_cast (Finset.card_filter_le (D x) p).trans (he.le.trans (Finset.le_sup hx))
  have hle := mul_le_mul_of_nonneg_right (min_le_left C (1 / 4))
    (show 0 ≤ (n : ℝ) / t by positivity)
  have hcase := hn A ha hs hu
  apply Exists.elim (hcase ?_)
  · rintro x ⟨hx, hb⟩
    exact (hsub x hx (fun r => t < (m x r : ℝ))).not_ge (hle.trans hb)
  intro x hx
  have hl := hsub x hx (fun r => (m x r : ℝ) ≤ t)
  refine ⟨hl.trans_le hle, ?_⟩
  have h := Finset.card_eq_sum_card_fiberwise
    (s := A.erase x) (t := D x) (f := fun y => dist y x)
    (fun y hy => Finset.mem_image_of_mem _ hy)
  change (A.erase x).card = ∑ r ∈ D x, m x r at h
  rw [Finset.card_erase_of_mem hx, ha] at h
  have he : (n : ℝ) - 1 = ∑ r ∈ D x, (m x r : ℝ) := by
    have hp : 1 ≤ n := by omega
    simpa [Nat.cast_sub hp] using congrArg (fun a : ℕ => (a : ℝ)) h
  have hu' := hl.trans_le (mul_le_mul_of_nonneg_right (min_le_right C (1 / 4))
    (show 0 ≤ (n : ℝ) / t by positivity))
  have hm := mul_lt_mul_of_pos_right hu' ht
  rw [mul_assoc, div_mul_cancel₀ _ ht.ne'] at hm
  change (n : ℝ) / 2 ≤ ∑ r ∈ (D x).filter (fun r => t < (m x r : ℝ)), (m x r : ℝ)
  linarith [count (D x) (m x) t]

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3_H2_R1
