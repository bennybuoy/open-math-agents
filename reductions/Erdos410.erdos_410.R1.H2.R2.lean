import OMAReductions.R_Erdos410_erdos_410_R1

namespace OMA.R_Erdos410_erdos_410_R1_H2_R2

open ArithmeticFunction

/-- A static divisor estimate. For a positive multiple x of r!, the distinct
divisors x/j for 1 ≤ j ≤ r contribute x times the r-th harmonic sum. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ r : ℕ, ∀ x : ℕ, Nat.factorial r ∣ x → A * x ≤ sigma 1 x

/-- For each fixed factorial, at least half of every sufficiently long
initial orbit segment consists of multiples of that factorial. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ≤ 2 * ((Finset.range k).filter (fun i => Nat.factorial r ∣ (sigma 1)^[i] n)).card

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R1.H2 := by
  intro h1 h2 n hn M
  obtain ⟨r, hr⟩ := h1 ((M + 1) ^ 2)
  obtain ⟨K, hK⟩ := h2 n hn r
  let hit := fun i : ℕ => Nat.factorial r ∣ (sigma 1)^[i] n
  have growth (k : ℕ) :
      ((M + 1) ^ 2) ^ ((Finset.range k).filter hit).card ≤ (sigma 1)^[k] n := by
    induction k with
    | zero => simpa using (show 1 ≤ n by omega)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Finset.range_add_one, Finset.filter_insert]
      by_cases hk : hit k
      · rw [if_pos hk, Finset.card_insert_of_notMem (by simp), pow_succ']
        exact (Nat.mul_le_mul_left _ ih).trans (hr _ hk)
      · rw [if_neg hk]
        apply ih.trans
        generalize (sigma 1)^[k] n = x
        by_cases hx : x = 0
        · simp [hx]
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors.mpr ⟨dvd_refl x, hx⟩)
  refine ⟨K, fun k hk => ?_⟩
  apply le_trans _ (growth k)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ M) k).trans
    (Nat.pow_le_pow_right (Nat.succ_pos M) (hK k hk))

end OMA.R_Erdos410_erdos_410_R1_H2_R2
