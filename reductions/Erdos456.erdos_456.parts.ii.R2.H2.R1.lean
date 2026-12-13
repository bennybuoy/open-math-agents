import OMAReductions.R_Erdos456_erdos_456_parts_ii_R2

namespace OMA.R_Erdos456_erdos_456_parts_ii_R2_H2_R1

open Nat Filter
open scoped Topology Classical

/-- Lower tail at the logarithmic scale. A union bound over the possible
multipliers in p = an + 1 suggests this from prime counting. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ᶠ N in atTop,
    (r + 1) * @count (· ∈ {n : ℕ | C * Erdos456.p n < n * Nat.log 2 n}) (fun _ ↦ Classical.propDecidable _) N ≤ N

/-- Small totient witnesses at every fixed fraction of the logarithmic scale. -/
def H2 : Prop :=
  ∀ D r : ℕ, ∀ᶠ N in atTop,
    (r + 1) * @count (· ∈ {n : ℕ | ¬ ∃ k : ℕ, 0 < k ∧ n ∣ totient k ∧
      D * k ≤ n * Nat.log 2 n}) (fun _ ↦ Classical.propDecidable _) N ≤ N

/-- Density diagonalization for paired exceptional sets. One can pass to
a summable subsequence and discard an initial segment of each exceptional
set so its counting bound holds at every cutoff. -/
def H3 : Prop :=
  ∀ B E : ℕ → Set ℕ,
    (∀ r : ℕ, ∀ᶠ N in atTop, (r + 1) * count (· ∈ B r) N ≤ N) →
    (∀ r : ℕ, ∀ᶠ N in atTop, (r + 1) * count (· ∈ E r) N ≤ N) →
    ∃ A : Set ℕ, Tendsto (fun N ↦ (count (· ∈ A) N : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ M : ℕ, ∀ᶠ n in atTop ⊓ 𝓟 A, ∃ r : ℕ, M ≤ r ∧ n ∉ B r ∧ n ∉ E r

theorem main : H1 → H2 → H3 → OMA.R_Erdos456_erdos_456_parts_ii_R2.H2 := by
  intro hp hw hd
  unfold H1 at hp
  choose C hC hbound using hp
  let B : ℕ → Set ℕ := fun r ↦ {n | C r * Erdos456.p n < n * Nat.log 2 n}
  let E : ℕ → Set ℕ := fun r ↦ {n | ¬ ∃ k : ℕ, 0 < k ∧ n ∣ totient k ∧
    C r * r * k ≤ n * Nat.log 2 n}
  obtain ⟨A, hA, ha⟩ := hd B E hbound (fun r ↦ hw (C r * r) r)
  refine ⟨A, hA, fun M ↦ ?_⟩
  filter_upwards [ha M] with n hn
  obtain ⟨r, hr, hb, he⟩ := hn
  have hl : n * Nat.log 2 n ≤ C r * Erdos456.p n := le_of_not_gt hb
  change ¬ ¬ ∃ k : ℕ, 0 < k ∧ n ∣ totient k ∧ C r * r * k ≤ n * Nat.log 2 n at he
  obtain ⟨k, hk, hdiv, hsize⟩ := not_not.mp he
  have hmem : k ∈ {j : ℕ | 0 < j ∧ n ∣ totient j} := ⟨hk, hdiv⟩
  have hm : Erdos456.m n ≤ k := Nat.sInf_le hmem
  refine ⟨(Nat.sInf_mem ⟨k, hmem⟩).1, (Nat.mul_le_mul hr hm).trans ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (hC r)
  rw [← mul_assoc]
  exact hsize.trans hl

end OMA.R_Erdos456_erdos_456_parts_ii_R2_H2_R1
