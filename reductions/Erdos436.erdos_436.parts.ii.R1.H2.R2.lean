import OMAReductions.R_Erdos436_erdos_436_parts_ii_R1

/-!
# Reduction to a linear bound on the first nonzero label in each progression

For a fixed completely additive map, a bounded multiplier can cancel the label of
any positive integer. Thus a sufficiently long initial run of zeros on the
progression through one with step `m` gives a triple centered at `x = m * u`.
The run need only have length proportional to `m`, since the two terms we test
are `x + 1` and `(x - 1)^2`.

This proves `H1`. In `H2` the first nonzero index on every such progression
is bounded by `C * m` for a single constant depending on the map. Neither
case asks for a uniform bound on the triple. Compactness supplies it in `main`.
-/

namespace OMA.R_Erdos436_erdos_436_parts_ii_R1_H2_R2

/-- Initial zero runs can be arbitrarily long relative to the step. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∀ f : ℕ → ZMod k,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ C : ℕ, ∃ m : ℕ, 2 ≤ m ∧ ∀ t : ℕ, t ≤ C * m → f (m * t + 1) = 0) →
    ∃ n : ℕ, 0 < n ∧ f n = 0 ∧ f (n + 1) = 0 ∧ f (n + 2) = 0

/-- The remaining case has a linear bound on the index of the first nonzero label. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∀ f : ℕ → ZMod k,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∃ C : ℕ, ∀ m : ℕ, 2 ≤ m → ∃ t : ℕ, t ≤ C * m ∧ f (m * t + 1) ≠ 0) →
    ∃ n : ℕ, 0 < n ∧ f n = 0 ∧ f (n + 1) = 0 ∧ f (n + 2) = 0

/-- Choose one positive representative for each attained label and raise it
to the power `k - 1` to obtain a multiplier with the opposite label. -/
lemma bounded_multipliers {k : ℕ} (hk : 0 < k) (f : ℕ → ZMod k)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) :
    ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∃ u : ℕ, 0 < u ∧ u ≤ B ∧ f (m * u) = 0 := by
  let : NeZero k := ⟨hk.ne'⟩
  let S := {c : ZMod k // ∃ a : ℕ, 0 < a ∧ f a = c}
  choose a ha hfa using fun c : S => c.property
  obtain ⟨B, hB⟩ := Finite.exists_le (fun c : S => (a c) ^ (k - 1))
  refine ⟨B, fun m hm => ?_⟩
  let c : S := ⟨f m, m, hm, rfl⟩
  have hpos := ha c
  have heq : f (a c) = f m := hfa c
  have hp (j : ℕ) : f ((a c) ^ j) = j • f (a c) := by
    induction j with
    | zero =>
      have h := hf 1 1 (by decide) (by decide)
      simp at h
      simpa using h
    | succ j ih =>
      rw [pow_succ, hf _ _ (by positivity) hpos, ih, succ_nsmul]
  refine ⟨(a c) ^ (k - 1), by positivity, hB c, ?_⟩
  calc
    f (m * (a c) ^ (k - 1)) = f (a c * (a c) ^ (k - 1)) := by
      rw [hf _ _ hm (by positivity), hf _ _ hpos (by positivity), heq]
    _ = f ((a c) ^ k) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    _ = 0 := by rw [hp, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The square of the left neighbor belongs to the progression. Odd order
then forces the label of the left neighbor itself to vanish. -/
theorem progression : H1 := by
  intro k hk ho f hf h
  obtain ⟨B, hB⟩ := bounded_multipliers (by omega) f hf
  obtain ⟨m, hm, hz⟩ := h (B * B)
  obtain ⟨u, hu, hub, center⟩ := hB m (by omega)
  let x := m * u
  have hx : 2 ≤ x := hm.trans (Nat.le_mul_of_pos_right m hu)
  have bound : u * x ≤ B * B * m := by
    calc
      u * x = u * u * m := by unfold x; ring
      _ ≤ B * B * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul hub hub)
  have right : f (x + 1) = 0 := hz u ((Nat.le_mul_of_pos_right u (by omega : 0 < x)).trans bound)
  have he : (x - 1) * (x - 1) = m * (u * (x - 2)) + 1 := by
    rw [← mul_assoc]
    change (x - 1) * (x - 1) = x * (x - 2) + 1
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hx
    rw [hv, show 2 + v - 1 = v + 1 by omega, show 2 + v - 2 = v by omega]
    ring
  have hdouble := hz (u * (x - 2)) ((Nat.mul_le_mul_left u (Nat.sub_le x 2)).trans bound)
  rw [← he, hf _ _ (by omega) (by omega)] at hdouble
  have left : f (x - 1) = 0 := by
    have hzero : k • f (x - 1) = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨r, hr⟩ := ho
    calc
      f (x - 1) = (2 * r + 1) • f (x - 1) := by
        rw [add_nsmul, mul_nsmul, two_nsmul, hdouble, smul_zero, zero_add, one_nsmul]
      _ = k • f (x - 1) := by rw [← hr]
      _ = 0 := hzero
  exact ⟨x - 1, by omega, left, by rwa [show x - 1 + 1 = x by omega],
    by rwa [show x - 1 + 2 = x + 1 by omega]⟩

theorem main : H1 → H2 → OMA.R_Erdos436_erdos_436_parts_ii_R1.H2 := by
  intro h₁ h₂ k hk ho
  let : NeZero k := ⟨by omega⟩
  let : TopologicalSpace (ZMod k) := ⊥
  let : DiscreteTopology (ZMod k) := ⟨rfl⟩
  let F (n : ℕ) (w : ℕ → ZMod k) := (n.primeFactorsList.map w).sum
  have cont (l : List ℕ) : Continuous (fun w : ℕ → ZMod k => (l.map w).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_of_discreteTopology (f := fun p : ZMod k × ZMod k => p.1 + p.2)).comp
        ((continuous_apply a).prodMk ih)
  let U (n : ℕ) := {w : ℕ → ZMod k | 0 < n ∧ F n w = 0 ∧ F (n + 1) w = 0 ∧ F (n + 2) w = 0}
  have op (n : ℕ) : IsOpen (U n) := by
    have single (i : ℕ) : IsOpen {w | F i w = 0} :=
      (isOpen_discrete ({0} : Set (ZMod k))).preimage (cont i.primeFactorsList)
    by_cases hn : 0 < n
    · simp only [U, hn, true_and]
      exact (single n).inter ((single (n + 1)).inter (single (n + 2)))
    · simp [U, hn]
  have cover : Set.univ ⊆ ⋃ n, U n := by
    intro w _
    let f (i : ℕ) := F i w
    have hf : (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) := by
      intro a b ha hb
      unfold f F
      rw [((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map w).sum_eq,
        List.map_append, List.sum_append]
    have ht : (∃ n : ℕ, 0 < n ∧ f n = 0 ∧ f (n + 1) = 0 ∧ f (n + 2) = 0) := by
      by_cases h : ∀ C : ℕ, ∃ m : ℕ, 2 ≤ m ∧ ∀ t : ℕ, t ≤ C * m → f (m * t + 1) = 0
      · exact h₁ k hk ho f hf h
      · push Not at h
        exact h₂ k hk ho f hf h
    obtain ⟨n, hn⟩ := ht
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  refine ⟨s.sup id, fun w => ?_⟩
  obtain ⟨n, hns, hn, hzero⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ w))
  exact ⟨n, Finset.mem_Icc.mpr ⟨hn, Finset.le_sup (f := id) hns⟩, hzero⟩

end OMA.R_Erdos436_erdos_436_parts_ii_R1_H2_R2
