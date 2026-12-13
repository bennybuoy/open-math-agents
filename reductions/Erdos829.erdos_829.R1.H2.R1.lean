import OMAReductions.R_Erdos829_erdos_829_R1

namespace OMA.R_Erdos829_erdos_829_R1_H2_R1

open scoped Classical

-- A fixed sum determines the pair once its order is specified.
def H1 : Prop :=
  ∀ a b c d : ℕ, a + b = c + d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 →
    (a ≤ b ↔ c ≤ d) → a = c

-- Count possible factors s at a single scale of the square root d.
def H2 : Prop :=
  ∃ C K N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ,
    ((Finset.range (n + 1)).filter fun s => ∃ d : ℕ,
      Nat.log 2 d = j ∧ s * (s ^ 2 + 3 * d ^ 2) = 4 * n).card ≤
      K * (Nat.log 2 n) ^ C

theorem main : H1 → H2 → OMA.R_Erdos829_erdos_829_R1.H2 := by
  intro unique bound
  obtain ⟨C, K, N, hb⟩ := bound
  refine ⟨C + 1, 4 * K, max N 2, ?_⟩
  intro n hn
  obtain ⟨hN, htwo⟩ := max_le_iff.mp hn
  let L := Nat.log 2 n
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by simpa using htwo)
  let S := fun j : ℕ => (Finset.range (n + 1)).filter fun s => ∃ d : ℕ,
    Nat.log 2 d = j ∧ s * (s ^ 2 + 3 * d ^ 2) = 4 * n
  let U := (Finset.range (L + 1)).biUnion S
  have hu : U.card ≤ (L + 1) * (K * L ^ C) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (L + 1), (S j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (L + 1), K * L ^ C :=
        Finset.sum_le_sum fun j _ => hb n hN j
      _ = _ := by simp
  let A := (Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n
  have witnesses : ∀ a ∈ A, ∃ b : ℕ, a ^ 3 + b ^ 3 = n :=
    fun _ ha => (Finset.mem_filter.mp ha).2
  choose! b h using witnesses
  let f := fun a : ℕ => (a + b a, decide (a ≤ b a))
  have hi : A.card ≤ (U ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      have he := h a ha
      have ha3 : a ≤ a ^ 3 := Nat.le_self_pow (by decide) a
      have hb3 : b a ≤ b a ^ 3 := Nat.le_self_pow (by decide) (b a)
      let d := (a - b a) + (b a - a)
      have hd : d ≤ n := by unfold d; omega
      have hid : (a + b a) * ((a + b a) ^ 2 + 3 * d ^ 2) = 4 * n := by
        rw [← he]
        rcases le_total a (b a) with hab | hab
        · have eq : b a = a + d := by unfold d; omega
          rw [eq]
          ring
        · have eq : a = b a + d := by unfold d; omega
          generalize b a = t at eq ⊢
          rw [eq]
          ring
      refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨Nat.log 2 d, Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.log_mono_right hd)), ?_⟩, Finset.mem_univ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show a + b a < n + 1 by omega),
        d, rfl, hid⟩
    · intro a ha c hc eq
      have hp := Prod.mk.inj eq
      exact unique a (b a) c (b c) hp.1 ((h a ha).trans (h c hc).symm)
        (by simpa using hp.2)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hi
  calc
    A.card ≤ _ := hi
    _ ≤ (2 * L) * (K * L ^ C) * 2 :=
      Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = 4 * K * L ^ (C + 1) := by ring

end OMA.R_Erdos829_erdos_829_R1_H2_R1
