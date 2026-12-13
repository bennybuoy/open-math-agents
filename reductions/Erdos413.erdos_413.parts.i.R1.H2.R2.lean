import OMAReductions.R_Erdos413_erdos_413_parts_i_R1

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2

open Finset
open scoped Classical

-- The shifted divisor bound. For positive arguments 2^ω counts squarefree
-- divisors, and the truncated subtraction contributes at most X extra units.
def H1 : Prop :=
  ∀ X d : ℕ, (∑ n ∈ Icc 1 X, 2 ^ (n - d).primeFactors.card) ≤
    X * (Nat.log 2 X + 2)

-- At scale X = 2^(k²), count survivors of just the first k shifts.
def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N + 1 ≤ k ∧
    let X := 2 ^ (k ^ 2)
    let S := (Icc k X).filter fun n =>
      ∀ d ∈ Icc 1 k, (n - d).primeFactors.card ≤ d
    (Nat.log 2 X + 1) * (X * (Nat.log 2 X + 2)) < S.card * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1.H2 := by
  intro moment count N
  obtain ⟨k, hk, hcount⟩ := count N
  let X : ℕ := 2 ^ (k ^ 2)
  let S := (Icc k X).filter fun n =>
    ∀ d ∈ Icc 1 k, (n - d).primeFactors.card ≤ d
  let D := range (Nat.log 2 X + 1)
  let w := fun (n d : ℕ) => (2 : ℕ) ^ (n - d).primeFactors.card
  have sub : S ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨h, h'⟩ := mem_Icc.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hn).1
    exact mem_Icc.mpr ⟨by omega, h'⟩
  by_contra! bad
  apply (Nat.not_lt_of_ge _ hcount)
  calc
    S.card * 2 ^ k = ∑ _n ∈ S, (2 : ℕ) ^ k := by simp
    _ ≤ ∑ n ∈ S, ∑ d ∈ D, w n d := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hnk, hgood⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hn
      obtain ⟨hkn, hnx⟩ := mem_Icc.mp hnk
      obtain ⟨d, hd, hlog, hfail⟩ := bad n (by omega)
      have hkd : k < d := by
        by_contra! h
        exact (Nat.not_lt_of_ge (hgood d (mem_Icc.mpr ⟨hd, h⟩))) hfail
      have hdD : d ∈ D := mem_range.mpr (Nat.lt_succ_of_le
        (hlog.trans (Nat.log_mono_right hnx)))
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (hkd.trans hfail).le) (single_le_sum (f := w n) (fun _ _ => Nat.zero_le _) hdD)
    _ = ∑ d ∈ D, ∑ n ∈ S, w n d := sum_comm
    _ ≤ ∑ _d ∈ D, X * (Nat.log 2 X + 2) := by
      refine sum_le_sum fun d _ => ?_
      exact le_trans (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _)) (moment X d)
    _ = (Nat.log 2 X + 1) * (X * (Nat.log 2 X + 2)) := by simp [D]

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2
