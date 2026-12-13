import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R1

/-!
# Descent by the least odd prime factor

Removing the least odd prime q leaves a cofactor m at least √n unless
the odd part is 1 or prime. Every witness at m survives at mq except q
itself. Among indices with a prime factor above a fixed bound, the
least failure retains such a factor after descent unless it lies in the
initial families. Outside those families m must then have exactly one
witness q, smaller
than every odd prime dividing m. In the latter case it suffices to
study the single extension m ↦ mq determined by m.
-/

open Filter Nat

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1_H2_R3

/-- Elementary factor selection for composite odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 0 → ¬ (∃ k r : ℕ, n = 2 ^ k * r ∧ (r = 1 ∨ r.Prime)) →
    ∃ m q : ℕ, n = m * q ∧ q.Prime ∧ Odd q ∧ q ≤ m ∧ (∀ r : ℕ, r.Prime → Odd r → r ∣ m → q ≤ r)

/-- The two initial families, and integers with bounded prime factors. -/
def H2 : Prop :=
  ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    ((∃ k r : ℕ, n = 2 ^ k * r ∧ (r = 1 ∨ r.Prime)) ∨
      (∀ p : ℕ, p.Prime → p ∣ n → p ≤ B)) →
    ∃ p : ℕ, (p.Prime ∧ p ∣ 2 ^ n + 1 ∧ ¬ p ∣ n ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)

/-- Only the unique witness can obstruct lifting. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, Odd q → q ≤ m → (∀ r : ℕ, r.Prime → Odd r → r ∣ m → q ≤ r) →
    (q.Prime ∧ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ m ∧ ¬ q ^ 2 ∣ 2 ^ (q - 1) - 1) →
    (∀ p : ℕ, (p.Prime ∧ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ m ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) → p = q) →
    ∃ p : ℕ, (p.Prime ∧ p ∣ 2 ^ (m * q) + 1 ∧ ¬ p ∣ (m * q) ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)

theorem selection : H1 := by
  intro n hn hi
  obtain ⟨k, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hne : r ≠ 1 := fun h => hi ⟨k, r, rfl, Or.inl h⟩
  have hp := Nat.minFac_prime hne
  obtain ⟨s, hs⟩ := Nat.minFac_dvd r
  have hso : 1 < s := by
    have hz : s ≠ 0 := by intro h; rw [hs, h, mul_zero, mul_zero] at hn; exact hn rfl
    have ho : s ≠ 1 := by
      intro h
      rw [h, mul_one] at hs
      exact hi ⟨k, r, rfl, Or.inr (hs.symm ▸ hp)⟩
    omega
  have hsd : s ∣ r := ⟨r.minFac, hs.trans (mul_comm _ _)⟩
  refine ⟨2 ^ k * s, r.minFac, ?_, hp, ?_, ?_, ?_⟩
  · calc
      _ = 2 ^ k * (r.minFac * s) := congrArg (2 ^ k * ·) hs
      _ = _ := by ring
  · exact (Nat.odd_mul.mp (show Odd (r.minFac * s) from hs ▸ hr)).1
  · exact (Nat.minFac_le_of_dvd hso hsd).trans
      (Nat.le_mul_of_pos_left s (by positivity))
  · intro t ht hot hd
    rcases ht.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h)
      subst t
      norm_num at hot
    · exact Nat.minFac_le_of_dvd ht.two_le (h.trans hsd)

theorem liftWitness {m q p : ℕ} (ho : Odd q) (hq : q.Prime)
    (hw : (p.Prime ∧ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ m ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)) (hne : p ≠ q) : (p.Prime ∧ p ∣ 2 ^ (m * q) + 1 ∧ ¬ p ∣ (m * q) ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
  refine ⟨hw.1, hw.2.1.trans ?_, ?_, hw.2.2.2⟩
  · rw [pow_mul]
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2 ^ m) 1
  · intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hw.1 hq).mp
      ((hw.1.dvd_mul.mp hd).resolve_left hw.2.2.1))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨b, hb⟩ := eventually_atTop.1 h3
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h2 0)
  let B := a + b + 2
  have aux : ∀ n : ℕ, n ≠ 0 → ∀ t : ℕ, t.Prime → t ∣ n → B < t →
      ∃ p : ℕ, (p.Prime ∧ p ∣ 2 ^ n + 1 ∧ ¬ p ∣ n ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn t ht hd htB
      have htn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      by_cases hi : (∃ k r : ℕ, n = 2 ^ k * r ∧ (r = 1 ∨ r.Prime))
      · exact ha n (by unfold B at htB; omega) (.inl hi)
      obtain ⟨m, q, rfl, hq, ho, hqm, hl⟩ := h1 n hn hi
      have hm : 0 < m := hq.pos.trans_le hqm
      have hlt := lt_mul_of_one_lt_right hm hq.one_lt
      have big : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ B < r := by
        rcases ht.dvd_mul.mp hd with h | h
        · exact ⟨t, ht, h, htB⟩
        have he := (Nat.prime_dvd_prime_iff_eq ht hq).mp h
        obtain ⟨k, s, hs, hms⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
        have hs1 : s ≠ 1 := by
          intro e
          simp [e] at hms
          exact hi ⟨k, q, by rw [hms], Or.inr hq⟩
        have hr := Nat.minFac_prime hs1
        have hd' : s.minFac ∣ m := (Nat.minFac_dvd s).trans (by rw [hms]; exact dvd_mul_left _ _)
        have hor : Odd s.minFac := by
          obtain ⟨u, hu⟩ := Nat.minFac_dvd s
          rw [hu] at hs
          exact (Nat.odd_mul.mp hs).1
        exact ⟨_, hr, hd', (he ▸ htB : B < q).trans_le (hl _ hr hor hd')⟩
      obtain ⟨r, hr, hd', hBr⟩ := big
      obtain ⟨p, hp⟩ := ih m hlt hm.ne' r hr hd' hBr
      by_cases he : ∃ u : ℕ, (u.Prime ∧ u ∣ 2 ^ m + 1 ∧ ¬ u ∣ m ∧ ¬ u ^ 2 ∣ 2 ^ (u - 1) - 1) ∧ u ≠ q
      · obtain ⟨u, hu, huq⟩ := he
        exact ⟨u, liftWitness ho hq hu huq⟩
      push Not at he
      have hrm := Nat.le_of_dvd hm hd'
      exact hb m (by unfold B at hBr; omega) q ho hqm hl (he p hp ▸ hp) he
  filter_upwards [h2 B, eventually_ne_atTop 0] with n h hn
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B
  · exact h (.inr hs)
  push Not at hs
  obtain ⟨p, hp, hd, hB⟩ := hs
  exact aux n hn p hp hd hB

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1_H2_R3
