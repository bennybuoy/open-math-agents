import OMAReductions.R_Erdos887_erdos_887_parts_ii_R1

namespace OMA.R_Erdos887_erdos_887_parts_ii_R1_H2_R1

open Finset

-- Localize the factor sums using the fourth-power inequality.
def H1 : Prop :=
  ∀ M n d q : ℕ, 1 ≤ M → n = d * q → n < d ^ 2 →
    (d ^ 2 - n) ^ 4 < M * n ^ 3 →
    d + q ≤ Nat.sqrt (4 * n) + M + 1

-- For a fixed sufficiently large pattern of arguments, the linear coefficient
-- of a monic quadratic taking square values there is bounded in this strip.
def H2 : Prop :=
  ∃ K : ℕ, ∀ T : Finset ℕ, K < T.card → ∃ B : ℕ,
    ∀ b r : ℕ, r ≤ 2 * b →
      (∀ t ∈ T, ∃ y : ℕ, y ^ 2 + r = 2 * b * t + t ^ 2) → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos887_erdos_887_parts_ii_R1.H2 := by
  rintro hloc ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro M hM
  classical
  have bounds : ∀ T : Finset ℕ, ∃ B : ℕ,
      ∀ b r : ℕ, K < T.card → r ≤ 2 * b →
        (∀ t ∈ T, ∃ y : ℕ, y ^ 2 + r = 2 * b * t + t ^ 2) → b ≤ B := by
    intro T
    by_cases h : K < T.card
    · obtain ⟨B, hb⟩ := hK T h
      exact ⟨B, fun b r _ => hb b r⟩
    · exact ⟨0, fun _ _ hk => (h hk).elim⟩
  choose B hB using bounds
  let P := (range (M + 2)).powerset
  refine ⟨(P.sup B + 1) ^ 2, ?_⟩
  intro n hn
  let b := Nat.sqrt (4 * n)
  have hb : b ^ 2 ≤ 4 * n := by rw [sq]; exact Nat.sqrt_le _
  have hu : 4 * n < (b + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  let S := n.divisors.filter fun d => n < d ^ 2 ∧ (d ^ 2 - n) ^ 4 < M * n ^ 3
  let f := fun d : ℕ => d + n / d - b
  have facts : ∀ d ∈ S, n / d < d ∧ b + f d = d + n / d ∧
      f d < M + 2 ∧ (d - n / d) ^ 2 + (4 * n - b ^ 2) = 2 * b * f d + f d ^ 2 := by
    intro d hd
    obtain ⟨hdv, hlt, hpow⟩ := mem_filter.mp hd
    have he : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hdv).1).symm
    have hq : n / d < d := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left d h]
    have gap : (d - n / d) ^ 2 + 4 * n = (d + n / d) ^ 2 := by
      have e := Nat.sub_add_cancel hq.le
      nlinarith [congrArg (fun x : ℕ => x ^ 2) e,
        congrArg (fun x : ℕ => x * (n / d)) e]
    have lower : b ≤ d + n / d := by
      by_contra! h
      have hs := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
      have hp : (d + n / d + 1) ^ 2 ≤ b ^ 2 := hs
      nlinarith only [hp, hb, gap, Nat.zero_le ((d - n / d) ^ 2), Nat.zero_le (d + n / d)]
    have eq : b + f d = d + n / d := Nat.add_sub_of_le lower
    refine ⟨hq, eq, by have := hloc M n d (n / d) hM he hlt hpow; omega, ?_⟩
    rw [← eq] at gap
    nlinarith [Nat.sub_add_cancel hb]
  have inj : Set.InjOn f ↑S := by
    intro d hd e he h
    obtain ⟨hdq, ed, _, gd⟩ := facts d hd
    obtain ⟨heq, ee, _, ge⟩ := facts e he
    rw [h] at ed gd
    have same : d - n / d = e - n / e := by
      have sq : (d - n / d) ^ 2 = (e - n / e) ^ 2 := by omega
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) sq
    omega
  change S.card ≤ K
  by_contra! hk
  have ht : S.image f ∈ P := by
    apply mem_powerset.mpr
    intro t ht
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (facts d hd).2.2.1
  have big : K < (S.image f).card := by rwa [card_image_of_injOn inj]
  have small : b ≤ B (S.image f) := by
    apply hB _ b (4 * n - b ^ 2) big
    · nlinarith [Nat.sub_add_cancel hb]
    intro t ht'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht'
    exact ⟨_, (facts d hd).2.2.2⟩
  have le : b ≤ P.sup B := small.trans (le_sup ht)
  nlinarith [Nat.pow_le_pow_left (Nat.succ_le_succ le) 2]

end OMA.R_Erdos887_erdos_887_parts_ii_R1_H2_R1
