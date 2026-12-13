import OMAReductions.R_Erdos855_erdos_855_R1

namespace OMA.R_Erdos855_erdos_855_R1_H2_R1

open scoped Nat.Prime

-- Elementary interval bookkeeping.
def H1 : Prop :=
  ∀ x y : ℕ, ((Finset.Ioc x (x + y)).filter Nat.Prime).card + π x = π (x + y)

-- Arbitrarily large block lengths with a uniform lower bound on their span.
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ∀ b : ℕ, n ≤ b → p n + p b ≤ p (n + b) + 1

-- Only strict drops relative to both incoming gaps need a separate estimate.
def H3 : Prop :=
  let p := Nat.nth Nat.Prime
  let gap := fun i : ℕ => p i - p (i - 1)
  ∃ k : ℕ, ∀ a b : ℕ, k < a → k < b →
    gap (a + b) < gap a → gap (a + b) < gap b →
    p a + p b ≤ p (a + b) + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos855_erdos_855_R1.H2 := by
  intro counts rows drops
  let p := Nat.nth Nat.Prime
  unfold H2 at rows
  unfold H3 at drops
  dsimp only at rows drops
  obtain ⟨k, hd⟩ := drops
  obtain ⟨n, hn, row⟩ := rows k
  have bound (a b : ℕ) (ha : n ≤ a) (hb : n ≤ b) :
      p a + p b ≤ p (a + b) + 1 := by
    have step (u v w s t : ℕ) (h : u + w ≤ s + 1) (bad : ¬ v + w ≤ t + 1)
        (hst : s < t) : t - s < v - u := by omega
    induction a, ha using Nat.le_induction generalizing b with
    | base => exact row b hb
    | succ a ha ia =>
      induction b, hb using Nat.le_induction with
      | base =>
        rw [Nat.add_comm (p _), Nat.add_comm _ n]
        exact row _ (by omega)
      | succ b hb ib =>
        apply Classical.byContradiction
        intro bad
        apply bad
        apply hd _ _ (by omega) (by omega)
        · specialize ia (b + 1) (by omega)
          rw [show a + 1 + (b + 1) - 1 = a + (b + 1) by omega, Nat.add_sub_cancel]
          have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show a + (b + 1) < a + 1 + (b + 1) by omega)
          exact step _ _ _ _ _ ia bad hm
        · rw [show a + 1 + (b + 1) - 1 = a + 1 + b by omega, Nat.add_sub_cancel]
          have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show a + 1 + b < a + 1 + (b + 1) by omega)
          rw [Nat.add_comm (p (a + 1))] at ib bad
          exact step _ _ _ _ _ ib bad hm
  refine ⟨p n, ?_⟩
  intro x y hx hy
  have lower (z : ℕ) (hz : p n ≤ z) : n ≤ π z := by
    rw [← Nat.primeCounting'_nth_eq n]
    exact Nat.monotone_primeCounting' (show p n ≤ z + 1 by omega)
  have upper (z : ℕ) : z + 1 ≤ p (π z) :=
    Nat.le_nth_count Nat.infinite_setOfPred_prime (z + 1)
  have h := bound (π x) (π y) (lower x hx) (lower y hy)
  have hs : x + y + 1 ≤ p (π x + π y) := by
    have := upper x
    have := upper y
    omega
  have hc : π (x + y) ≤ π x + π y := Nat.le_nth_of_count_le hs
  rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  have := counts x y
  omega

end OMA.R_Erdos855_erdos_855_R1_H2_R1
