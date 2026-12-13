import OMAReductions.R_Erdos101_erdos_101_R2_H1_R7

namespace OMA.R_Erdos101_erdos_101_R2_H1_R7_H2_R1

open EuclideanGeometry
open scoped Classical

/-! First count rank-one rectangles on the xz projection. After factoring a on
a dense subfamily, the second count only compares two records in a single
y-row. The common column factor is essential for cancellation on mixed triangles. -/

/-- Pure finite averaging and rank-one extraction. -/
def H1 : Prop :=
  ∀ (X : Finset ℝ²) [Nonempty X] (T : Finset (X × X × X))
    (a : X → X → ℝˣ) (m : ℝ),
    (Fintype.card (X × X) : ℝ) * m ≤
      ∑ p : X × X, (((T.filter fun e => (∃ y, (p.1,y,p.2) ∈ T) ∧ (∃ y, (e.1,y,p.2) ∈ T) ∧ (∃ y, (p.1,y,e.2.2) ∈ T) ∧
    a e.1 e.2.2 * a p.1 p.2 = a e.1 p.2 * a p.1 e.2.2)).card : ℝ) →
    ∃ U : Finset (X × X × X), U ⊆ T ∧ m ≤ U.card ∧
      ∃ f g : X → ℝˣ, ∀ e ∈ U, a e.1 e.2.2 = f e.1 * g e.2.2

theorem extract : H1 := by
  intro X hn T a m h
  obtain ⟨p, _, hp⟩ := Finset.exists_le_of_sum_le
    (f := fun _ : X × X => m) (g := fun p => (((T.filter fun e => (∃ y, (p.1,y,p.2) ∈ T) ∧ (∃ y, (e.1,y,p.2) ∈ T) ∧ (∃ y, (p.1,y,e.2.2) ∈ T) ∧
    a e.1 e.2.2 * a p.1 p.2 = a e.1 p.2 * a p.1 e.2.2)).card : ℝ))
    Finset.univ_nonempty (by simpa using h)
  refine ⟨(T.filter fun e => (∃ y, (p.1,y,p.2) ∈ T) ∧ (∃ y, (e.1,y,p.2) ∈ T) ∧ (∃ y, (p.1,y,e.2.2) ∈ T) ∧
    a e.1 e.2.2 * a p.1 p.2 = a e.1 p.2 * a p.1 e.2.2), Finset.filter_subset _ _, hp,
    fun x => a x p.2, fun z => a p.1 z / a p.1 p.2, ?_⟩
  intro e he
  rw [← mul_div_assoc, eq_div_iff_mul_eq']
  exact (Finset.mem_filter.mp he).2.2.2.2

/-- Positive density of vanishing two-by-two minors on the xz support. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)) (a b : S → S → ℝˣ),
    N ≤ S.card → (NonCollinearFor 5 (S : Set ℝ²) ∧
  (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) → c * (S.card : ℝ)^2 ≤ T.card →
    r * (S.card : ℝ)^4 ≤ ∑ p : S × S, (((T.filter fun e => (∃ y, (p.1,y,p.2) ∈ T) ∧ (∃ y, (e.1,y,p.2) ∈ T) ∧ (∃ y, (p.1,y,e.2.2) ∈ T) ∧
    a e.1 e.2.2 * a p.1 p.2 = a e.1 p.2 * a p.1 e.2.2)).card : ℝ)

/-- Cubic collision count for normalized b in rows when a already factors. -/
def H3 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 < t ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (U : Finset (S × S × S)) (a b : S → S → ℝˣ)
      (f g : S → ℝˣ),
    N ≤ S.card → (NonCollinearFor 5 (S : Set ℝ²) ∧
  (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) → r * (S.card : ℝ)^2 ≤ U.card →
    (∀ e ∈ U, a e.1 e.2.2 = f e.1 * g e.2.2) →
    t * (S.card : ℝ)^3 ≤ ∑ w : S, (((U.filter fun e => (∃ x : S, (x,e.2.1,w) ∈ U) ∧
    b e.2.1 e.2.2 / g e.2.2 = b e.2.1 w / g w)).card : ℝ)

set_option maxHeartbeats 230000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R7.H2 := by
  intro hav hrect hrow δ hδ _
  obtain ⟨r, hr, N, hN⟩ := hrect (3 * δ / 16) (by positivity)
  obtain ⟨t, ht, M, hM⟩ := hrow r hr
  refine ⟨1, t, ht, max 1 (max N M), ?_⟩
  intro S SL SR B B' T a b d hs hc hB _ _ _ _ hsub hd _ _ _ _ _ _ heq _ hi hl hw
  obtain ⟨hs₁, hs₂⟩ := max_le_iff.mp hs
  obtain ⟨hn, hm⟩ := max_le_iff.mp hs₂
  letI : Nonempty S := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs₁
    exact ⟨⟨x,hx⟩⟩
  have recT : (NonCollinearFor 5 (S : Set ℝ²) ∧
  (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) := by
    refine ⟨hc, hi, ?_⟩
    intro e he
    obtain ⟨_, _, _, hxy, hxz, hyz, hL⟩ := hl e he
    exact ⟨hxy, hxz, hyz, (hB _).mp (hsub hL), (hw e he).1, (hw e he).2.1⟩
  have count := hN S T a b hn recT (by rw [heq]; exact hd)
  obtain ⟨U, hu, hsize, f, g, ha⟩ := hav S T a (r * (S.card : ℝ)^2) (by
    refine le_trans ?_ count
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    exact le_of_eq (by ring))
  have recU : (NonCollinearFor 5 (S : Set ℝ²) ∧
  (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) :=
    ⟨hc, hi.mono (show (U : Set (S × S × S)) ⊆ T from hu),
      fun e he => recT.2.2 e (hu he)⟩
  have rows := hM S U a b f g hm recU hsize ha
  obtain ⟨w, _, hmass⟩ := Finset.exists_le_of_sum_le
    (f := fun _ : S => t * (S.card : ℝ)^2)
    (g := fun w => (((U.filter fun e => (∃ x : S, (x,e.2.1,w) ∈ U) ∧
    b e.2.1 e.2.2 / g e.2.2 = b e.2.1 w / g w)).card : ℝ)) Finset.univ_nonempty (by
      refine le_trans ?_ rows
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact le_of_eq (by ring))
  let V := (U.filter fun e => (∃ x : S, (x,e.2.1,w) ∈ U) ∧
    b e.2.1 e.2.2 / g e.2.2 = b e.2.1 w / g w)
  have vu : V ⊆ U := Finset.filter_subset _ _
  let j : S → ℝˣ := fun y => b y w / g w
  have hb : ∀ e ∈ V, b e.2.1 e.2.2 = j e.2.1 * g e.2.2 := by
    intro e he
    exact (div_eq_iff_eq_mul.mp (Finset.mem_filter.mp he).2.2)
  refine ⟨V, vu.trans hu, hmass, {1}, by simp, ?_⟩
  rintro x y z ⟨u,hu'⟩ ⟨v,hv⟩ ⟨s,hss⟩
  have dd : d x y = b y u / a x u := (hw _ (hu (vu hu'))).2.2
  have ax : a x z = f x * g z := ha _ (vu hv)
  have au : a x u = f x * g u := ha _ (vu hu')
  have byu : b y u = j y * g u := hb _ hu'
  have byz : b y z = j y * g z := hb _ hss
  rw [Finset.mem_singleton, dd, ax, au, byu, byz]
  rw [mul_div_mul_right_eq_div, div_eq_one, ← mul_div_assoc, div_eq_iff_eq_mul]
  ac_rfl

end OMA.R_Erdos101_erdos_101_R2_H1_R7_H2_R1
