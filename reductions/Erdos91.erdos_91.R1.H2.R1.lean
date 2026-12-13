import OMAReductions.R_Erdos91_erdos_91_R1

namespace OMA.R_Erdos91_erdos_91_R1_H2_R1

open Finset EuclideanGeometry
open scoped Classical

/-- On a common finite distance spectrum a similarity preserves total pair distance.
For a nonempty spectrum its maximum forces the scale factor to be one. -/
def H1 : Prop :=
  ∀ (A B : Finset ℝ²), distanceSet A = distanceSet B →
    ∀ f : ℝ² ≃ᵈ ℝ², f '' (A : Set ℝ²) = (B : Set ℝ²) →
      (∑ a ∈ A, ∑ b ∈ A, dist a b) = ∑ a ∈ B, ∑ b ∈ B, dist a b

/-- A sufficient local exchange conjecture. In some optimum one nonzero point
can move without introducing any new length, changing its sum of distances
to the fixed points. This is stronger than mere nonuniqueness. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (S : Finset ℝ²) (x y : ℝ²),
    S.card + 1 = n ∧ 0 ∈ S ∧ x ∉ S ∧ y ∉ S ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances (insert x S) ≤ distinctDistances C) ∧
    (∀ z ∈ S, dist y z ∈ distanceSet (insert x S)) ∧
    (∑ z ∈ S, dist x z) ≠ ∑ z ∈ S, dist y z

lemma total_insert (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) :
    (∑ a ∈ insert x S, ∑ b ∈ insert x S, dist a b) =
      (∑ z ∈ S, dist x z) + ((∑ z ∈ S, dist x z) + ∑ a ∈ S, ∑ b ∈ S, dist a b) := by
  simp only [sum_insert hx, dist_self, zero_add, sum_add_distrib, dist_comm _ x]

theorem main : H1 → H2 → OMA.R_Erdos91_erdos_91_R1.H2 := by
  rintro hinv ⟨N, h⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S, x, y, hs, ho, hx, hy, hmin, hrad, hne⟩ := h n hn
  have cy : (insert y S).card = n := (card_insert_of_notMem hy).trans hs
  have sub : distanceSet (insert y S) ⊆ distanceSet (insert x S) := by
    intro d hd
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb,hnab⟩ := mem_offDiag.mp hab
    dsimp only at ha hb hnab
    change dist a b ∈ distanceSet (insert x S)
    rcases mem_insert.mp ha with ea | haS <;> rcases mem_insert.mp hb with eb | hbS
    · exact (hnab (ea.trans eb.symm)).elim
    · rw [ea]
      exact hrad b hbS
    · rw [eb, dist_comm]
      exact hrad a haS
    · exact mem_image.mpr ⟨(a,b), mem_offDiag.mpr
        ⟨mem_insert_of_mem haS, mem_insert_of_mem hbS, hnab⟩, rfl⟩
  have eq := eq_of_subset_of_card_le sub (hmin _ cy)
  refine ⟨insert x S, insert y S, (card_insert_of_notMem hx).trans hs, cy,
    mem_insert_of_mem ho, mem_insert_of_mem ho, hmin, ?_, ?_⟩
  · exact fun C hc => (card_le_card sub).trans (hmin C hc)
  · rintro ⟨f, hf⟩
    have ht := hinv _ _ eq.symm f hf
    rw [total_insert S x hx, total_insert S y hy] at ht
    apply hne
    linarith

end OMA.R_Erdos91_erdos_91_R1_H2_R1
