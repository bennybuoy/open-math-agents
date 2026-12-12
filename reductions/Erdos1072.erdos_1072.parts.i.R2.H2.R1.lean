import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R1

open Finset

/-- A first moment bound on arbitrarily far out intervals. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ x : ℕ, b ≤ x ∧
    10 * (∑ q ∈ ((Ioc x (2 * x)).filter Nat.Prime), ((range (q - 1)).filter fun n => Nat.ModEq q (n.factorial + 1) 0).card) ≤ 11 * ((Ioc x (2 * x)).filter Nat.Prime).card

/-- More than a tenth of the primes have two or more early solutions. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ x : ℕ, b ≤ x →
    ((Ioc x (2 * x)).filter Nat.Prime).card < 10 * (((Ioc x (2 * x)).filter Nat.Prime).filter fun q => 2 ≤ ((range (q - 1)).filter fun n => Nat.ModEq q (n.factorial + 1) 0).card).card

/-- Wilson's theorem identifies the minimum when the early range is empty. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → ((range (q - 1)).filter fun n => Nat.ModEq q (n.factorial + 1) 0).card = 0 → Erdos1072.f q = q - 1

lemma wilson_step : H3 := by
  intro q hq hz
  have hw : Nat.ModEq q ((q - 1).factorial + 1) 0 := by
    rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
      Nat.cast_one, (Nat.prime_iff_fac_equiv_neg_one hq.ne_one).mp hq, neg_add_cancel]
  unfold Erdos1072.f
  refine le_antisymm (Nat.sInf_le hw) (le_csInf ⟨q - 1, hw⟩ ?_)
  intro n hn
  by_contra! hlt
  have hp : 0 < ((range (q - 1)).filter fun n => Nat.ModEq q (n.factorial + 1) 0).card :=
    card_pos.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr hlt, hn⟩⟩
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1072_erdos_1072_parts_i_R2.H2 := by
  intro hmean htwo hzero p _
  obtain ⟨b, hb⟩ := htwo
  obtain ⟨x, hx, hsum⟩ := hmean (max b p)
  have hd := hb x (le_trans (le_max_left b p) hx)
  let primes := (Ioc x (2 * x)).filter Nat.Prime
  let hits := fun q : ℕ => ((range (q - 1)).filter fun n => Nat.ModEq q (n.factorial + 1) 0).card
  change 10 * (∑ q ∈ primes, hits q) ≤ 11 * primes.card at hsum
  change primes.card < 10 * (primes.filter fun q => 2 ≤ hits q).card at hd
  by_contra hnone
  have lower : primes.card + (primes.filter fun q => 2 ≤ hits q).card ≤
      ∑ q ∈ primes, hits q := by
    calc
      _ = ∑ q ∈ primes, (1 + if 2 ≤ hits q then 1 else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hi, hprime⟩ := mem_filter.mp hq
        have hn : hits q ≠ 0 := fun hz =>
          hnone ⟨q, ⟨hprime, hzero q hprime hz⟩,
            lt_of_le_of_lt ((le_max_right b p).trans hx) (mem_Ioc.mp hi).1⟩
        split <;> omega
  omega

end OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R1
