import OMAReductions.R_Erdos954_erdos_954_R2

namespace OMA.R_Erdos954_erdos_954_R2_H2_R1

open Finset Erdos954

private theorem gap (hm : StrictMono rosen) (t : ℕ) :
    ∃ k : ℕ, rosen k ≤ t ∧ t < rosen (k+1) := by
  induction t with
  | zero => exact ⟨0, rosen_zero.le, by simp [rosen_one]⟩
  | succ t ih =>
    obtain ⟨k,hk,hu⟩ := ih
    by_cases h : t+1 < rosen (k+1)
    · exact ⟨k,by omega,h⟩
    · have hs : rosen (k+1) < rosen (k+1+1) := hm (Nat.lt_succ_self (k+1))
      exact ⟨k+1,by omega,by omega⟩

/-- The finite greedy construction agrees with the final sequence on each
prefix. Inside the gap exactly k pairs have first index zero. -/
def H1 : Prop := StrictMono rosen ∧ ∀ k : ℕ,
  IsLeast {t : ℕ | pairCount rosen k t < t} (rosen (k+1)) ∧
  ∀ t : ℕ, rosen k ≤ t → t < rosen (k+1) →
    pairCount rosen k t =
      ((range (t+1) ×ˢ range (t+1)).filter (fun p : ℕ × ℕ =>
        0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ t)).card + k

/-- Lower bound on the number of old sums in a terminal segment of
one gap, up to and including the first failed threshold. -/
def H2 : Prop := ∀ ε > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
  ∀ k t : ℕ, rosen k ≤ t → t < rosen (k+1) →
    (rosen (k+1) : ℝ) - t ≤
      (pairCount rosen k (rosen (k+1)) : ℝ) - pairCount rosen k t +
        C * (t : ℝ)^((1:ℝ)/4+ε)

theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_R2.H2 := by
  rintro ⟨hm,hg⟩ tails B hB ε hε
  obtain ⟨C,hC,ht⟩ := tails ε hε
  let a := (1:ℝ)/4+ε
  have ha : 0 ≤ a := by dsimp [a]; linarith
  refine ⟨C * (2:ℝ)^a, by positivity, ?_⟩
  intro N _ r j hn
  let x := j*2^r
  let y := (j+1)*2^r
  have hy : y = x + 2^r := by simp [x,y,add_mul]
  obtain ⟨i,hi,hix⟩ := gap hm x
  obtain ⟨k,hk,hky⟩ := gap hm y
  have hik : i ≤ k := by
    by_contra! h
    have hki : rosen (k+1) ≤ rosen i := hm.monotone (show k+1 ≤ i by omega)
    have hxy : x ≤ y := by rw [hy]; exact Nat.le_add_right _ _
    exact (not_le_of_gt hky) (hki.trans (hi.trans hxy))
  have low : x ≤ pairCount rosen i x := by
    by_contra! h
    exact (not_le_of_gt hix) ((hg i).1.2 (show x ∈ {t : ℕ | pairCount rosen i t < t} from h))
  have high : pairCount rosen k (rosen (k+1)) < rosen (k+1) := (hg k).1.1
  have ex := (hg i).2 x hi hix
  have ey := (hg k).2 y hk hky
  rw [← hB x] at ex
  rw [← hB y] at ey
  have base : (x:ℝ) ≤ (B x:ℝ) + k := by
    exact_mod_cast (show x ≤ B x + k by omega)
  have top : (pairCount rosen k (rosen (k+1)):ℝ) < rosen (k+1) := by exact_mod_cast high
  have tail := ht k y hk hky
  rw [ey, Nat.cast_add] at tail
  have scale : C * (y:ℝ)^a ≤ C * (2:ℝ)^a * (N:ℝ)^a := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (show y ≤ 2*N from hn)) ha) hC
  have width : (y:ℝ) = (x:ℝ) + (2:ℝ)^r := by exact_mod_cast hy
  change (B y:ℝ) - B x - (2:ℝ)^r ≤ C * (2:ℝ)^a * (N:ℝ)^a
  dsimp [a] at scale ⊢
  linarith only [base, top, tail, scale, width]

end OMA.R_Erdos954_erdos_954_R2_H2_R1
