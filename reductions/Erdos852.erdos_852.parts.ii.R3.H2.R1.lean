import OMAReductions.R_Erdos852_erdos_852_parts_ii_R3

/-!
# Prime gap correlations indexed by permutations

For each permutation count windows satisfying just the equalities along
its cycles. The identity contributes the entire sample size. H2 asks
for cancellation against the other correlations to within one window
length at one scale per dyadic interval. The determinant argument below
proves the finite inversion formula H1 for arbitrary words.
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R3_H2_R1

open Finset Erdos852
open scoped Classical

def H1 : Prop :=
  ∀ (t : ℕ) (f : Fin t → ℕ),
    (∑ σ : Equiv.Perm (Fin t), if (∀ i, f (σ i) = f i) then (Equiv.Perm.sign σ : ℤ) else 0) =
      if Function.Injective f then 1 else 0

def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ t : ℕ, k ≤ t ∧ t < 2*k ∧
      (∑ σ : Equiv.Perm (Fin t), (Equiv.Perm.sign σ : ℤ) *
        ((range (2^(r*t))).filter fun a => ∀ i, primeGap (a + (σ i).val) = primeGap (a + i.val)).card) < (t : ℤ)

theorem inversion : H1 := by
  intro t f
  let M : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => if f i = f j then 1 else 0
  trans M.det
  · rw [Matrix.det_apply']
    apply sum_congr rfl
    intro σ _
    by_cases h : (∀ i, f (σ i) = f i)
    · simp [M, h, show ∀ i, f (σ i) = f i from h]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hz : (∏ j, M (σ j) j) = 0 := prod_eq_zero (mem_univ i) (by simp [M, hi])
      rw [hz, mul_zero]
  split_ifs with hf
  · have he : M = 1 := by
      ext i j
      simp [M, Matrix.one_apply, hf.eq_iff]
    rw [he, Matrix.det_one]
  · unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i,j,hij,hne⟩ := hf
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [M, hij]

lemma count_windows (h : H1) (N t : ℕ) :
    (∑ σ : Equiv.Perm (Fin t), (Equiv.Perm.sign σ : ℤ) *
        ((range N).filter fun a => ∀ i, primeGap (a + (σ i).val) = primeGap (a + i.val)).card) =
      ∑ a ∈ range N, if Function.Injective (fun i : Fin t => primeGap (a + i.val)) then (1 : ℤ) else 0 := by
  simp_rw [← h t]
  rw [sum_comm (s := range N)]
  apply sum_congr rfl
  intro σ _
  rw [← sum_filter]
  simp [mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos852_erdos_852_parts_ii_R3.H2 := by
  intro h hscale
  apply OMA.R_Erdos852_erdos_852_parts_ii_R3.series_iff.mpr
  apply OMA.R_Erdos852_erdos_852_parts_ii_R3.exponential_iff.mp
  intro r
  obtain ⟨K,hK⟩ := hscale (7*r+1) (by omega)
  refine ⟨4*K+4, ?_⟩
  intro H hH n hn hr
  let k := H/4
  have hk : K ≤ k := by dsimp [k]; omega
  obtain ⟨t,ht1,ht2,htmass⟩ := hK k hk
  have ht : 0 < t := by dsimp [k] at *; omega
  have hlo : 2*t ≤ H := by dsimp [k] at *; omega
  have hhi : H ≤ 7*t := by dsimp [k] at *; omega
  have hn' : n+t ≤ 2^((7*r+1)*t) := by
    have hbase : n ≤ 2^(7*r*t) := by
      refine hn.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
      rw [show 7*r*t = r*(7*t) by ring]
      exact Nat.mul_le_mul_left r hhi
    rw [add_mul, one_mul, pow_add]
    have hpos : 0 < 2^(7*r*t) := by positivity
    calc
      _ ≤ 2^(7*r*t) + 2^(7*r*t)*t :=
        Nat.add_le_add hbase (Nat.le_mul_of_pos_left t hpos)
      _ = 2^(7*r*t)*(t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  rw [count_windows h] at htmass
  apply htmass.not_ge
  have sub : Ico n (n+t) ⊆ range (2^((7*r+1)*t)) :=
    fun _ ha => mem_range.mpr ((mem_Ico.mp ha).2.trans_le hn')
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by split <;> norm_num))
  have hc : (t : ℤ) = ∑ _a ∈ Ico n (n+t), (1 : ℤ) := by simp
  rw [hc]
  apply sum_le_sum
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_Ico.mp ha
  have inj : Function.Injective (fun i : Fin t => primeGap (a + i.val)) := by
    intro i j he
    have eq : a + i.val = a + j.val :=
      hr (Set.mem_Ico.mpr (by omega)) (Set.mem_Ico.mpr (by omega)) he
    exact Fin.ext (by omega)
  rw [if_pos inj]

end OMA.R_Erdos852_erdos_852_parts_ii_R3_H2_R1
