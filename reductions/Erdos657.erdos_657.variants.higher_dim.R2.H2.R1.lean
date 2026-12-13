import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R2

/-!
# Extracting a dense family of pairs with bounded distance multiplicity

H1 counts a family by its fibers and is proved below. H2 asks for a quarter
of the square of the set size in ordered pairs, with each length used at
most n/t times *within the chosen family*. It imposes no restriction on
the lengths of discarded pairs. Taking t = 4M pays for the density loss.
-/

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R2_H2_R1

open scoped EuclideanGeometry

/-- A scaled bound on each fiber gives a bound on the domain size. -/
def H1 : Prop :=
  ∀ (X : Type) (s : Finset X) (f : X → ℝ) (t n : ℕ),
    (∀ r : ℝ, t * (s.filter fun x => f x = r).card ≤ n) →
    t * s.card ≤ (s.image f).card * n

theorem count_fibers : H1 := by
  intro X s f t n h
  calc
    t * s.card = ∑ r ∈ s.image f, t * (s.filter fun x => f x = r).card := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f) (fun x hx => Finset.mem_image_of_mem f hx) (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _r ∈ s.image f, n := Finset.sum_le_sum fun r _ => h r
    _ = _ := by simp

/-- Dense partial distance coloring with arbitrarily small linear color classes. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (ℝ^k),
    A.card = n → (A : Set (ℝ^k)).IsIsoscelesFree →
    ∃ P ⊆ A.offDiag, n * n ≤ 4 * P.card ∧
      ∀ r : ℝ, t * (P.filter fun p => dist p.1 p.2 = r).card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_variants_higher_dim_R2.H2 := by
  intro h1 h2 k hk M
  obtain ⟨N, hN⟩ := h2 k hk (4 * M)
  refine ⟨max N 1, ?_⟩
  intro n hn A ha hi
  obtain ⟨P, hp, hd, hf⟩ := hN n (le_of_max_le_left hn) A ha hi
  let f := fun p : (ℝ^k) × (ℝ^k) => dist p.1 p.2
  have hc : (P.image f).card ≤ distinctDistances A :=
    Finset.card_le_card (Finset.image_mono f hp)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from le_of_max_le_right hn)
  calc
    M * n * n = M * (n * n) := Nat.mul_assoc _ _ _
    _ ≤ M * (4 * P.card) := Nat.mul_le_mul_left _ hd
    _ = 4 * M * P.card := by ring
    _ ≤ (P.image f).card * n := h1 _ P f _ _ hf
    _ ≤ distinctDistances A * n := Nat.mul_le_mul_right _ hc

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R2_H2_R1
