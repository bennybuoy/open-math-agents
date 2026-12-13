import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R2

namespace OMA.R_Erdos695_erdos_695_variants_upperBound_R2_H1_R1

open Filter Real

/-- Average outdegree at least one. Dead ends are allowed, and a child
shared by several parents contributes once for each incident edge. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) (children : ℕ → ℕ → Finset ℕ) (layer : ℕ → Finset ℕ),
    (∀ i x y : ℕ, y ∈ children i x ↔
      (x < y ∧ y ≤ x * 2 ^ (C * (Nat.log 2 (i + 1) + 1))) ∧
      y % x = 1 ∧ ∀ p ≤ N, Nat.Prime p → p ∣ y → p = y) →
    layer 0 = {2} → (∀ i, layer (i+1) = (layer i).biUnion (children i)) →
    ∀ k : ℕ, k < 2 ^ N →
    (layer k).card ≤ ∑ x ∈ layer k, (children k x).card

def H2 : Prop :=
  ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    ((C * (j + 1) + 1 : ℕ) : ℝ) ≤ (j : ℝ) ^ (1 + ε)

theorem linear_budget : H2 := by
  intro C ε he
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (2 * (C : ℝ) + 1)] with j hj h
  change 2 * (C : ℝ) + 1 ≤ (j : ℝ) ^ ε at h
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  rw [Real.rpow_add (by linarith : (0 : ℝ) < j), Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg C)]

theorem main : H1 → H2 → OMA.R_Erdos695_erdos_695_variants_upperBound_R2.H1 := by
  rintro ⟨C, hC⟩ hb
  refine ⟨fun j => C * (j + 1) + 1, hb C, fun N => ?_⟩
  classical
  let children (i x : ℕ) := (Finset.Ioc x (x * 2 ^ (C * (Nat.log 2 (i + 1) + 1)))).filter
    (fun y => y % x = 1 ∧ ∀ p ≤ N, Nat.Prime p → p ∣ y → p = y)
  let layer : ℕ → Finset ℕ := Nat.rec {2} (fun i S => S.biUnion (children i))
  have next (i : ℕ) : layer (i+1) = (layer i).biUnion (children i) := rfl
  have count := hC N children layer (by simp [children]) rfl next
  have live (k : ℕ) (hk : k ≤ 2 ^ N) : (layer k).Nonempty := by
    induction k with
    | zero => exact ⟨2, by simp [layer, Nat.rec]⟩
    | succ k ih =>
      have hp := (Finset.card_pos.mpr (ih (by omega))).trans_le (count k hk)
      by_contra hempty
      apply hp.ne'
      apply Finset.sum_eq_zero
      intro x hx
      by_contra hn
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      exact hempty ⟨y, by rw [next]; exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩
  have path (k x : ℕ) (hx : x ∈ layer k) :
      ∃ a : ℕ → ℕ, a 0 = 2 ∧ a k = x ∧
        (∀ i < k, a (i+1) ∈ children i (a i)) := by
    induction k generalizing x with
    | zero =>
      simp [layer, Nat.rec] at hx
      exact ⟨fun _ => 2, rfl, hx.symm, by simp⟩
    | succ k ih =>
      rw [next, Finset.mem_biUnion] at hx
      obtain ⟨z, hz, he⟩ := hx
      obtain ⟨a, ha, haz, hs⟩ := ih z hz
      refine ⟨fun i => if i ≤ k then a i else x, by simp [ha], by simp, ?_⟩
      intro i hi
      by_cases h : i = k
      · subst i
        simpa [haz] using he
      · simp only [if_pos (show i + 1 ≤ k by omega), if_pos (show i ≤ k by omega)]
        exact hs i (by omega)
  obtain ⟨x, hx⟩ := live (2 ^ N) le_rfl
  obtain ⟨a, ha, _, hs⟩ := path _ x hx
  have step (i : ℕ) (hi : i < 2 ^ N) :=
    hs i hi
  simp only [children, Finset.mem_filter, Finset.mem_Ioc] at step
  refine ⟨a, ha, ?_, fun i hi => (step i hi).2.1, ?_, ?_⟩
  · intro i k hik hk
    induction k with
    | zero => omega
    | succ k ih =>
      have h := (step k hk).1.1
      by_cases e : i = k
      · exact e.symm ▸ h
      · exact (ih (by omega) (by omega)).trans h
  · intro k hk
    cases k with
    | zero =>
      rw [ha]
      intro p _ hp hd
      exact le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
    | succ k => exact (step k hk).2.2
  · intro j hj
    let d := C * (j + 1)
    have bound (k : ℕ) (hk : k ≤ 2 ^ j) : a k ≤ 2 ^ (1 + k * d) := by
      induction k with
      | zero => simp [ha]
      | succ k ih =>
        have hl : Nat.log 2 (k + 1) ≤ j := by
          simpa using Nat.log_mono_right (b := 2) hk
        have ht := (step k (hk.trans (Nat.pow_le_pow_right (by decide) hj))).1.2
        refine ht.trans ?_
        rw [Nat.succ_mul, ← add_assoc, pow_add]
        exact Nat.mul_le_mul (ih (by omega)) (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left C (Nat.succ_le_succ hl)))
    refine (bound _ le_rfl).trans (Nat.pow_le_pow_right (by decide) ?_)
    change 1 + 2 ^ j * d ≤ 2 ^ j * (d + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have : 0 < 2 ^ j := by positivity
    omega

end OMA.R_Erdos695_erdos_695_variants_upperBound_R2_H1_R1
