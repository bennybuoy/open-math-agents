import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1

/-! H1 asks for a packing estimate for separated small triangles, allowing
segments and points. The weight includes a boundary term for thin triangles.
H2 is a lattice estimate: choose a longest base in the sup norm and slice
perpendicular to its dominant coordinate, using a third point of maximal
absolute determinant. The proof groups points by their signs against all
translated base lines and retains just three witnesses per group. -/

namespace OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R2

def H1 : Prop :=
  let D := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let L := fun (p q : ℤ × ℤ) => max |q.1-p.1| |q.2-p.2|
  ∃ B : ℕ, ∀ (m : ℕ), 0 < m → ∀ (ι : Type) (I : Finset ι)
    (a b c : ι → ℤ × ℤ),
    let V := fun i => ({a i, b i, c i} : Finset (ℤ × ℤ))
    let U := I.biUnion V
    (∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, L p q < |D p q r - 2*(m:ℤ)^2|) →
    (∀ i ∈ I, |D (a i) (b i) (c i)| ≤ 2*(m:ℤ)^2) →
    (∀ p ∈ U, ∀ q ∈ U, ∀ i ∈ I, ∀ x ∈ V i, ∀ y ∈ V i,
      (2*(m:ℤ)^2 < D p q x ↔ 2*(m:ℤ)^2 < D p q y)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ p q : ℤ × ℤ,
      ∀ x ∈ V i, ∀ y ∈ V j,
        L p q < |D p q x - 2*(m:ℤ)^2| ∧ L p q < |D p q y - 2*(m:ℤ)^2| ∧
        (D p q x - 2*(m:ℤ)^2) * (D p q y - 2*(m:ℤ)^2) < 0) →
    (∑ i ∈ I, (1 + (L (a i) (b i)).natAbs + (D (a i) (b i) (c i)).natAbs)) ≤ B*m^2

def H2 : Prop :=
  let D := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let L := fun (p q : ℤ × ℤ) => max |q.1-p.1| |q.2-p.2|
  ∀ T : Finset (ℤ × ℤ), T.Nonempty → ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
    T.card ≤ 4 * (1 + (L a b).natAbs + (D a b c).natAbs)

theorem main : H1 → H2 → OMA.R_Erdos352_erdos_352_R1_H1_R1.H1 := by
  classical
  rintro ⟨B, pack⟩ count
  refine ⟨4*B, ?_⟩
  intro m hm S gap _ _
  let D := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let L := fun (p q : ℤ × ℤ) => max |q.1-p.1| |q.2-p.2|
  let t := 2*(m:ℤ)^2
  have ht : 0 ≤ t := by unfold t; positivity
  let f := fun x : ℤ × ℤ => {z : (ℤ × ℤ) × (ℤ × ℤ) | z.1 ∈ S ∧ z.2 ∈ S ∧ t < D z.1 z.2 x}
  let I := S.image f
  let T := fun i => S.filter (fun x => f x = i)
  have pick : ∀ i ∈ I, ∃ a b c, a ∈ T i ∧ b ∈ T i ∧ c ∈ T i ∧
      (T i).card ≤ 4 * (1 + (L a b).natAbs + (D a b c).natAbs) := by
    intro i hi
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hi
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := count (T i) ⟨x, Finset.mem_filter.mpr ⟨hx,e⟩⟩
    exact ⟨a,b,c,ha,hb,hc,h⟩
  choose! a b c h using pick
  let V := fun i => ({a i, b i, c i} : Finset (ℤ × ℤ))
  have mem : ∀ i ∈ I, ∀ x ∈ V i, x ∈ S ∧ f x = i := by
    intro i hi x hx
    apply Finset.mem_filter.mp (show x ∈ T i from ?_)
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (h i hi).1
    · exact (h i hi).2.1
    · exact (h i hi).2.2.1
  have sub : I.biUnion V ⊆ S := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    exact (mem i hi x hx).1
  have low : ∀ i ∈ I, ∀ x ∈ V i, ∀ y ∈ V i, ∀ z ∈ V i, D x y z ≤ t := by
    intro i hi x hx y hy z hz
    by_contra! big
    have e : f z = f x := (mem i hi z hz).2.trans (mem i hi x hx).2.symm
    have hz' : (x,y) ∈ f z := ⟨(mem i hi x hx).1, (mem i hi y hy).1, big⟩
    rw [e] at hz'
    have bad : t < D x y x := hz'.2.2
    simp [D, ht.not_gt] at bad
  have bound := pack m hm _ I a b c
    (fun p hp q hq r hr => gap p (sub hp) q (sub hq) r (sub hr))
  have small : ∀ i ∈ I, |D (a i) (b i) (c i)| ≤ t := by
    intro i hi
    have ha : a i ∈ V i := by simp [V]
    have hb : b i ∈ V i := by simp [V]
    have hc : c i ∈ V i := by simp [V]
    refine abs_le.mpr ⟨?_, low i hi _ ha _ hb _ hc⟩
    have rev := low i hi _ hb _ ha _ hc
    unfold D at *
    linarith
  have strict : ∀ p ∈ S, ∀ q ∈ S, ∀ x ∈ S, D p q x ≠ t := by
    intro p hp q hq x hx e
    have g : L p q < |D p q x - t| := gap p hp q hq x hx
    rw [e, sub_self, abs_zero] at g
    exact (le_trans (abs_nonneg _) (le_max_left _ _)).not_gt g
  have coherent : ∀ p ∈ I.biUnion V, ∀ q ∈ I.biUnion V, ∀ i ∈ I,
      ∀ x ∈ V i, ∀ y ∈ V i, (t < D p q x ↔ t < D p q y) := by
    intro p hp q hq i hi x hx y hy
    have e := (mem i hi x hx).2.trans (mem i hi y hy).2.symm
    have same : (p,q) ∈ f x ↔ (p,q) ∈ f y := by rw [e]
    simpa only [f, Set.mem_setOf_eq, sub hp, sub hq, true_and] using same
  have total := bound small coherent (by
    intro i hi j hj ne
    obtain ⟨⟨p,q⟩,diff⟩ := Set.ext_iff.not.mp ne |> not_forall.mp
    refine ⟨p,q,?_⟩
    intro x hx y hy
    obtain ⟨xs,ex⟩ := mem i hi x hx
    obtain ⟨ys,ey⟩ := mem j hj y hy
    rw [← ex, ← ey] at diff
    change ¬ ((p ∈ S ∧ q ∈ S ∧ t < D p q x) ↔ (p ∈ S ∧ q ∈ S ∧ t < D p q y)) at diff
    by_cases hp : p ∈ S
    · by_cases hq : q ∈ S
      · simp only [hp,hq,true_and] at diff
        refine ⟨gap p hp q hq x xs, gap p hp q hq y ys, ?_⟩
        change (D p q x - t) * (D p q y - t) < 0
        have nx := strict p hp q hq x xs
        have ny := strict p hp q hq y ys
        rcases lt_or_gt_of_ne nx with lt | gt
        · exact mul_neg_of_neg_of_pos (by omega) (by omega)
        · exact mul_neg_of_pos_of_neg (by omega) (by omega)
      · simp [hq] at diff
    · simp [hp] at diff)
  calc
    S.card = ∑ i ∈ I, (T i).card := Finset.card_eq_sum_card_image f S
    _ ≤ ∑ i ∈ I, 4 * (1 + (L (a i) (b i)).natAbs + (D (a i) (b i) (c i)).natAbs) :=
      Finset.sum_le_sum fun i hi => (h i hi).2.2.2
    _ ≤ 4*B*m^2 := by
      rw [← Finset.mul_sum, mul_assoc]
      exact Nat.mul_le_mul_left 4 total

end OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R2
