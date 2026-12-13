import OMAReductions.R_Erdos91_erdos_91_R1_H2_R1

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R1_H2_R1.H1 := by
  intro A B h f hf
  have maps : ∀ a ∈ A, f a ∈ B := by
    intro a ha
    change f a ∈ (B : Set ℝ²)
    rw [← hf]
    exact ⟨a, ha, rfl⟩
  have onto : ∀ b ∈ B, ∃ a ∈ A, f a = b := by
    intro b hb
    change b ∈ (B : Set ℝ²) at hb
    rw [← hf] at hb
    exact hb
  refine sum_bij (fun a _ => f a) (fun a ha => maps a ha) ?_ (fun b hb => by obtain ⟨x, hx, ex⟩ := onto b hb; exact ⟨x, hx, ex⟩) ?_
  · exact fun _ _ _ _ he => f.injective he
  intro a ha
  refine sum_bij (fun b _ => f b) (fun b hb => maps b hb)
    (fun _ _ _ _ he => f.injective he) ?_ ?_
  · exact fun b hb => by obtain ⟨x, hx, ex⟩ := onto b hb; exact ⟨x, hx, ex⟩
  intro b hb
  by_cases e : a = b
  · simp [e]
  have mem : ∀ (S : Finset ℝ²) (x y : ℝ²), x ∈ S → y ∈ S → x ≠ y →
      dist x y ∈ distanceSet S := by
    intro S x y hx hy ne
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx, hy, ne⟩, rfl⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image (distanceSet A) id
    ⟨_, mem A a b ha hb e⟩
  change ∀ d ∈ distanceSet A, d ≤ m at hmax
  have pos := (dist_pos.mpr e).trans_le (hmax _ (mem A a b ha hb e))
  have upper : (Dilation.ratio f : ℝ) * m ≤ m := by
    obtain ⟨⟨x,y⟩, hp, he⟩ := mem_image.mp hm
    obtain ⟨hx, hy, ne⟩ := mem_offDiag.mp hp
    change dist x y = m at he
    conv_lhs => rw [← he, ← Dilation.dist_eq]
    apply hmax
    rw [h]
    exact mem B _ _ (maps x hx) (maps y hy) (f.injective.ne ne)
  have lower : m ≤ (Dilation.ratio f : ℝ) * m := by
    rw [h] at hm
    obtain ⟨⟨x,y⟩, hp, he⟩ := mem_image.mp hm
    obtain ⟨hx, hy, ne⟩ := mem_offDiag.mp hp
    change dist x y = m at he
    change x ≠ y at ne
    obtain ⟨u, hu, rfl⟩ := onto x hx
    obtain ⟨v, hv, rfl⟩ := onto y hy
    rw [Dilation.dist_eq] at he
    exact he.ge.trans (mul_le_mul_of_nonneg_left
      (hmax _ (mem A u v hu hv (fun eq => ne (congrArg f eq)))) (by positivity))
  have scale : (Dilation.ratio f : ℝ) = 1 :=
    mul_right_cancel₀ pos.ne' ((le_antisymm upper lower).trans (one_mul m).symm)
  rw [Dilation.dist_eq, scale, one_mul]
