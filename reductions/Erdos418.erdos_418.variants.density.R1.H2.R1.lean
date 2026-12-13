import OMAReductions.R_Erdos418_erdos_418_variants_density_R1

/-!
For k = 6, 10, 14, ... parity forces every preimage to be twice
an odd number m ≤ k. Thus we can work with a linear range of odd
inputs. The remaining estimate asks for a uniform deficit in the
number of distinct outputs in this progression. Restriction to this
progression is a sufficient condition and may strengthen the problem.
-/

namespace OMA.R_Erdos418_erdos_418_variants_density_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 6 ≤ k → k % 4 = 2 → n - n.totient = k →
    ∃ m : ℕ, Odd m ∧ m ≤ k ∧ 2 * m - m.totient = k

theorem parity_reduction : H1 := by
  intro n k hk hr he
  have hn := Nat.totient_even (n := n) (by omega)
  obtain ⟨a, ha⟩ := hn
  obtain ⟨m, rfl⟩ : 2 ∣ n := by omega
  rcases Nat.even_or_odd m with hm | hm
  · have ht := Nat.totient_two_mul_of_even hm
    obtain ⟨b, hb⟩ := Nat.totient_even (n := m) (by omega)
    obtain ⟨t, ht'⟩ := hm
    omega
  · rw [Nat.totient_two_mul_of_odd hm] at he
    have := Nat.totient_le m
    exact ⟨m, hm, by omega, he⟩

def H2 : Prop :=
  ∃ d M₀ : ℕ, 1 ≤ d ∧ ∀ M : ℕ, M₀ ≤ M →
    d * (((Finset.range (4 * M + 4)).filter (fun m : ℕ => m % 2 = 1) |>.image
      (fun m : ℕ => 2 * m - m.totient)).filter
        (fun k : ℕ => 6 ≤ k ∧ k < 4 * M + 4 ∧ k % 4 = 2)).card + M ≤ d * M

theorem main : H1 → H2 → OMA.R_Erdos418_erdos_418_variants_density_R1.H2 := by
  intro h₁ h₂
  obtain ⟨d, M₀, hd, h⟩ := h₂
  refine ⟨8 * d, 4 * M₀ + 16, by omega, ?_⟩
  intro N hN
  let M := N / 4 - 1
  have hM : M₀ ≤ M := by unfold M; omega
  have hMN : 4 * M + 4 ≤ N := by unfold M; omega
  have hsize : N ≤ 8 * M := by unfold M; omega
  let A := (Finset.range M).image (fun i : ℕ => 4 * i + 6)
  let B := (((Finset.range (4 * M + 4)).filter (fun m : ℕ => m % 2 = 1) |>.image
      (fun m : ℕ => 2 * m - m.totient)).filter
        (fun k : ℕ => 6 ≤ k ∧ k < 4 * M + 4 ∧ k % 4 = 2))
  let C := (Finset.Ico 2 N).filter (fun k : ℕ =>
    ∀ n ≤ k * k, n - n.totient ≠ k)
  have hA : A.card = M := by
    unfold A
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    dsimp at hij
    omega
  have hsub : A ⊆ B ∪ C := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    replace hi := Finset.mem_range.mp hi
    apply Finset.mem_union.mpr
    by_cases hb : 4 * i + 6 ∈ B
    · exact Or.inl hb
    right
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro n _ he
    obtain ⟨m, hm, hmk, heq⟩ := h₁ n _ (by omega) (by omega) he
    apply hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, ?_, heq⟩, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.odd_iff.mp hm⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le B C)
  rw [hA] at hc
  have hx := Nat.mul_le_mul_left d hc
  rw [Nat.mul_add] at hx
  have hy : d * B.card + M ≤ d * M := h M hM
  have hz : M ≤ d * C.card := by omega
  exact hsize.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 hz)

end OMA.R_Erdos418_erdos_418_variants_density_R1_H2_R1
