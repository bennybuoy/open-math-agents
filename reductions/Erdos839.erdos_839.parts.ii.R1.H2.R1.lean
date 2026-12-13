import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1

namespace OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R1

/-- Dyadic condensation with a threshold. On [2^k, 2^(k+1)) the scaled
reciprocal mass is at most one unless the left endpoint is small, in
which case it is at most C. The extra C covers index zero. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), 0 < a 0 → StrictMono a →
    ∀ C L : ℕ, 1 ≤ C →
      (C : ℚ) * (∑ i ∈ Finset.range (2 ^ L), (1 : ℚ) / (a i : ℚ)) ≤
        ((L + C * (1 + ((Finset.range L).filter
          (fun k => a (2 ^ k) ≤ C * 2 ^ k)).card) : ℕ) : ℚ)

/-- Finite obstruction. If at least a 1/C fraction of the first L dyadic
indices have slope at most C times their index, a forbidden chord occurs
within the first 2^L steps. Only the finite prefix is constrained. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ S : ℕ → ℕ, S 0 = 0 →
      (∀ n : ℕ, n < 2 ^ L → S n < S (n + 1)) →
      (∀ n : ℕ, n + 1 < 2 ^ L →
        S (n + 1) - S n < S (n + 2) - S (n + 1)) →
      L ≤ C * ((Finset.range L).filter (fun k =>
        S (2 ^ k + 1) - S (2 ^ k) ≤ C * 2 ^ k)).card →
      ∃ i j k : ℕ, j < k ∧ k ≤ i ∧ i < 2 ^ L ∧ S (i + 1) + S j = S i + S k

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_ii_R1.H2 := by
  intro hmass hforce S hzero hinc hconv havoid m hm
  let a : ℕ → ℕ := fun i => S (i + 1) - S i
  have ha : StrictMono a := strictMono_nat_of_lt_succ hconv
  have hp : 0 < a 0 := Nat.sub_pos_of_lt (hinc 0)
  let C := 4 * m
  have hc : 1 ≤ C := by unfold C; omega
  obtain ⟨L₀, hL₀⟩ := hforce C hc
  refine ⟨2 ^ (L₀ + C + 2), ?_⟩
  intro N hN
  let d := Nat.log 2 N
  let L := d + 1
  have hd : L₀ + C + 2 ≤ d := Nat.le_log_of_pow_le (by decide) hN
  let B := ((Finset.range L).filter (fun k => a (2 ^ k) ≤ C * 2 ^ k)).card
  have hs : C * B < L := by
    by_contra! h
    obtain ⟨i, j, k, hj, hk, _, he⟩ :=
      hL₀ L (by unfold L; omega) S hzero (fun n _ => hinc n) (fun n _ => hconv n) h
    exact havoid i j k hj hk he
  have hb : L + C * (1 + B) ≤ 4 * d := by
    rw [Nat.mul_add, Nat.mul_one]
    unfold L at *
    omega
  have hr : N < 2 ^ L := Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self d)
  let F := (Finset.range (N + 1)).filter (fun i => a i ≤ N)
  have hsub : F ⊆ Finset.range (2 ^ L) := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hr)
  let T := ∑ i ∈ F, (1 : ℚ) / (a i : ℚ)
  have ht : (C : ℚ) * T ≤ ((4 * d : ℕ) : ℚ) := by
    calc
      _ ≤ (C : ℚ) * (∑ i ∈ Finset.range (2 ^ L), (1 : ℚ) / (a i : ℚ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ ((L + C * (1 + B) : ℕ) : ℚ) := hmass a hp ha C L hc
      _ ≤ _ := by exact_mod_cast hb
  change (m : ℚ) * T ≤ (d : ℚ)
  unfold C at ht
  push_cast at ht
  linarith only [ht]

end OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R1
