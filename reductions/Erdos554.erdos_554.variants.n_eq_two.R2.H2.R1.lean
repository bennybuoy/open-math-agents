import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R2

/-!
A partial cover by triangle-free graphs suffices. The construction problem
only controls the total number of missed ordered pairs (including loops).
Discard vertices with more than twice the average number of misses, then
greedily pack mutually covered vertices and resolve overlaps by a fixed choice function.
-/

open Filter SimpleGraph

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R1

private theorem pack {N k : ℕ} (G : Fin k → SimpleGraph (Fin N))
    (B : Fin N → Finset (Fin N))
    (cover : ∀ x y, y ∉ B x → ∃ i, (G i).Adj x y)
    (d n : ℕ) (s : Finset (Fin N)) (hd : 0 < d)
    (small : ∀ x ∈ s, (B x).card ≤ d) (size : n * d ≤ s.card) :
    ∃ v : Fin n → Fin N, (∀ j, v j ∈ s) ∧ ∀ x y, x ≠ y → ∃ i, (G i).Adj (v x) (v y) := by
  classical
  induction n generalizing s with
  | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun x => Fin.elim0 x⟩
  | succ n ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have h := Finset.le_card_sdiff (B x) s
    have hx' := small x hx
    -- Keep the image inside the remaining set.
    obtain ⟨v, hv, he⟩ := ih (s \ B x)
      (fun y hy => small y (Finset.mem_sdiff.mp hy).1) (by omega)
    refine ⟨Fin.cons x v, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hx
      | succ j => exact (Finset.mem_sdiff.mp (hv j)).1
    intro p q hpq
    cases p using Fin.cases <;> cases q using Fin.cases
    · exact (hpq rfl).elim
    · rename_i j
      exact cover x (v j) (Finset.mem_sdiff.mp (hv j)).2
    · rename_i j
      obtain ⟨i, hi⟩ := cover x (v j) (Finset.mem_sdiff.mp (hv j)).2
      exact ⟨i, hi.symm⟩
    · exact he _ _ (fun e => hpq (congrArg Fin.succ e))

/-- Finite Ramsey theorem in matrix form, including the bridge to the library minimum. -/
def H1 : Prop := ∀ k n : ℕ, 0 < k → ∀ f : Fin n → Fin n → Fin k,
  (∀ x y, f x y = f y x) →
  (∀ x y z, x ≠ y → y ≠ z → x ≠ z → f x y = f y z → f y z ≠ f x z) →
  n ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

/-- The open construction problem. The graphs need not be edge disjoint.
Each list B x contains x and all partners missed at x. -/
def H2 : Prop := ∃ a : ℝ, 1 / 2 < a ∧ ∀ᶠ k : ℕ in atTop,
  ∃ N d m : ℕ, (k : ℝ) ^ a ≤ (m : ℝ) ∧
    4 * m ^ k * d ≤ N ∧ 0 < d ∧
    ∃ (G : Fin k → SimpleGraph (Fin N)) (B : Fin N → Finset (Fin N)),
      (∀ i x y z, (G i).Adj x y → (G i).Adj y z → ¬ (G i).Adj x z) ∧
      (∀ x y, y ∉ B x → ∃ i, (G i).Adj x y) ∧
      (∑ x, (B x).card) ≤ N * d

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2.H2 := by
  classical
  rintro ram ⟨a, ha, build⟩
  refine ⟨1, one_pos, a - 1 / 2, sub_pos.mpr ha, ?_⟩
  filter_upwards [build, eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with k hk hk0 hl
  change 1 ≤ Real.log (k : ℝ) at hl
  obtain ⟨N, d, m, hm, hN, hd, G, B, tri, cover, total⟩ := hk
  let s := Finset.univ.filter fun x => (B x).card ≤ 2 * d
  let t := Finset.univ \ s
  have bad : t.card * (2 * d) ≤ N * d := by
    calc
      _ = ∑ _x ∈ t, 2 * d := by simp
      _ ≤ ∑ x ∈ t, (B x).card := by
        apply Finset.sum_le_sum
        intro x hx
        have h := (Finset.mem_sdiff.mp hx).2
        simp [s] at h
        exact h.le
      _ ≤ ∑ x, (B x).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
      _ ≤ _ := total
  have half : t.card * 2 ≤ N := by
    rw [← mul_assoc] at bad
    exact Nat.le_of_mul_le_mul_right bad hd
  have count := Finset.le_card_sdiff s Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at count
  change N - s.card ≤ t.card at count
  have size : m ^ k * (2 * d) ≤ s.card := by
    rw [show 4 * m ^ k * d = 2 * (m ^ k * (2 * d)) by ring] at hN
    omega
  obtain ⟨v, _, hv⟩ := pack G B cover (2*d) (m^k) s (by omega)
    (fun x hx => (Finset.mem_filter.mp hx).2) size
  letI : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  let f := fun x y => Classical.epsilon fun i => (G i).Adj (v x) (v y)
  have edge : ∀ x y, x ≠ y → (G (f x y)).Adj (v x) (v y) :=
    fun x y h => Classical.epsilon_spec (hv x y h)
  have bound : m ^ k ≤ multicolourGraphRamsey k (completeGraph (Fin 3)) := by
    apply ram k _ hk0 f
    · intro x y
      unfold f
      congr 1
      funext i
      exact propext ⟨fun h => h.symm, fun h => h.symm⟩
    intro x y z xy yz xz e e'
    have h := edge x y xy
    have g := edge x z xz
    rw [e] at h
    rw [← e'] at g
    exact tri _ _ _ _ h (edge y z yz) g
  have kp : 0 < (k : ℝ) := by positivity
  have base : 1 * Real.sqrt (k : ℝ) * (k : ℝ) ^ (a - 1/2 : ℝ) = (k : ℝ) ^ a := by
    rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add kp, add_sub_cancel]
  rw [base]
  exact le_trans (pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith))
    ((div_le_self (by positivity) hl).trans hm) k) (by exact_mod_cast bound)

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R1
