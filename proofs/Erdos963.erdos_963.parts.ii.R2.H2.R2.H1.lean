import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2_H2_R2

open Finset
open scoped nonZeroDivisors

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R2.H1 := by
  classical
  intro A
  let I := {p : A × A // p.1.val ≠ p.2.val}
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun p : I => p.val.1.val - p.val.2.val) (fun p => sub_ne_zero.mpr p.property)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples ℤ⁰ A g
  have h (x : ℝ) (hx : x ∈ A) : ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * g x := by
    obtain ⟨z, hz⟩ := hd x hx
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose! f hf using h
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    by_contra hne
    have hn : g (x - y) ≠ 0 := hg ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩
    apply hn
    rw [map_sub, sub_eq_zero]
    have hd0 : d.val ≠ 0 := nonZeroDivisors.ne_zero d.property
    apply mul_left_cancel₀ (show (d.val : ℚ) ≠ 0 by exact_mod_cast hd0)
    rw [← hf x hx, ← hf y hy, he]
  · have hs (s : Finset ℝ) (hs : s ⊆ A) :
        ((∑ x ∈ s, f x : ℤ) : ℚ) = (d.val : ℚ) * g (∑ x ∈ s, x) := by
      rw [Int.cast_sum, map_sum, mul_sum]
      exact sum_congr rfl fun x hx => hf x (hs hx)
    intro s h₁ t h₂ he
    apply Int.cast_injective (α := ℚ)
    rw [hs s h₁, hs t h₂, he]
