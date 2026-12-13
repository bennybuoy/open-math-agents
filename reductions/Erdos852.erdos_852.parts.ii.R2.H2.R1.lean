import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2

/-!
Count ways to erase one entry from a window of k+1 gaps so that the remaining
values are distinct. A run of length 2k contributes k(k+1) such choices.
The counting hypothesis allows up to k² choices, including contributions
from windows with a repeated value.
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1

open scoped Classical

/-- Sliding windows inside an injective interval of an arbitrary sequence. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (n k N : ℕ), n + k ≤ N →
    Set.InjOn f (Set.Ico n (n + 2 * k)) →
    k * (k + 1) ≤ (((Finset.range N) ×ˢ (Finset.range (k + 1))).filter fun p =>
      Set.InjOn f (Set.Ico p.1 (p.1 + (k + 1)) \ {p.1 + p.2})).card

theorem sliding : H1 := by
  classical
  intro f n k N hN hi
  have hs : (Finset.Ico n (n + k)) ×ˢ (Finset.range (k + 1)) ⊆ (((Finset.range N) ×ˢ (Finset.range (k + 1))).filter fun p =>
      Set.InjOn f (Set.Ico p.1 (p.1 + (k + 1)) \ {p.1 + p.2})) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hu.trans_le hN), hb⟩, hi.mono ?_⟩
    intro i h
    have hh : i ∈ Set.Ico a (a + (k + 1)) := h.1
    simp only [Set.mem_Ico] at hh ⊢
    omega
  simpa using Finset.card_le_card hs

/-- Aggregate one-deletion count for prime gaps at exponential cutoffs. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (((Finset.range (2 ^ (a * k) + k)) ×ˢ (Finset.range (k + 1))).filter fun p =>
      Set.InjOn primeGap (Set.Ico p.1 (p.1 + (k + 1)) \ {p.1 + p.2})).card ≤ k * k

theorem main : H1 → H2 → OMA.R_Erdos852_erdos_852_parts_ii_R2.H2 := by
  intro slide count j hj
  obtain ⟨K,hK⟩ := count (4 * j) (by omega)
  refine ⟨2 ^ (j * (2 * (K + 1))), ?_⟩
  intro x hx n hn H run
  have hxlog : j * (2 * (K + 1)) ≤ Nat.log 2 x :=
    Nat.le_log_of_pow_le (by decide) hx
  by_contra bad
  let k := H / 2
  have hH : 2 * (K + 1) < H :=
    lt_of_mul_lt_mul_left (hxlog.trans_lt (lt_of_not_ge bad)) (Nat.zero_le j)
  have hk : K ≤ k := by omega
  have hpos : 0 < k := by omega
  have he : j * H ≤ 4 * j * k := by
    calc
      _ ≤ j * (4 * k) := Nat.mul_le_mul_left j (by omega)
      _ = _ := by ring
  have hx' : x < 2 ^ (4 * j * k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hi : Set.InjOn primeGap (Set.Ico n (n + 2 * k)) := by
    refine Set.InjOn.mono ?_ run
    intro i h
    simp only [Set.mem_Ico] at h ⊢
    omega
  have h := (slide primeGap n k _ (Nat.add_le_add_right (hn.trans hx').le k) hi).trans (hK k hk)
  rw [Nat.mul_succ] at h
  omega

end OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1
