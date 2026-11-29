import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R2

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

private lemma valuation_bound {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : p ∣ 1 + q ^ k) (he : q ∣ p + 1) :
    (p + 1).factorization 2 ≤ 1 := by
  by_contra! h
  have hd4 := (Nat.prime_two.pow_dvd_iff_le_factorization (n := p + 1)
    (by omega)).2 (show 2 ≤ (p + 1).factorization 2 by omega)
  norm_num at hd4
  have hp3 : p % 4 = 3 := by omega
  have hp2 : p ≠ 2 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have he' := (ZMod.natCast_eq_zero_iff _ _).2 he
  push_cast at he'
  have hneg : (p : ZMod q) = -1 := by linear_combination he'
  have hsym : legendreSym q p = legendreSym q (-1) := by
    simpa [legendreSym] using congrArg (quadraticChar (ZMod q)) hneg
  have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr hq2
  have hs : legendreSym p q = 1 := by
    rw [legendreSym.at_neg_one hq2] at hsym
    rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h1 | h3
    · rw [legendreSym.quadratic_reciprocity_one_mod_four h1 hp2, hsym,
        ZMod.χ₄_nat_one_mod_four h1]
    · rw [legendreSym.quadratic_reciprocity_three_mod_four h3 hp3, hsym,
        ZMod.χ₄_nat_three_mod_four h3, neg_neg]
  have hd' := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hd'
  have hpow : (q : ZMod p) ^ k = -1 := by linear_combination hd'
  change quadraticChar (ZMod p) (Int.cast (q : ℤ)) = 1 at hs
  simp only [Int.cast_natCast] at hs
  have hc := congrArg (quadraticChar (ZMod p)) hpow
  rw [map_pow, hs, one_pow] at hc
  have hm := legendreSym.at_neg_one (p := p) hp2
  rw [ZMod.χ₄_nat_three_mod_four hp3] at hm
  simp only [legendreSym, Int.cast_neg, Int.cast_one] at hm
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  refine ⟨2, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq hq2 hk hsq hf hv j hj
  refine le_trans (Finset.card_le_card (t := Finset.range 2) ?_) (by simp)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hpF, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpD, he⟩ := Finset.mem_filter.mp hpF
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (valuation_bound
    (Nat.prime_of_mem_primeFactors hpD) hq hq2 (Nat.dvd_of_mem_primeFactors hpD) he))
