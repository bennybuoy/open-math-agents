import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3

/-! Split off odd primes of exponent one by strong induction, tracking the divisor sum. -/

open Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3.H1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases core : ∀ p : ℕ, p.Prime → 2 < p → p ∣ k → p ^ 2 ∣ k
    · exact ⟨k, ∅, core, by simp⟩
    push Not at core
    obtain ⟨p, hp, hp2, ⟨m, rfl⟩, hsq⟩ := core
    have hpm : ¬ p ∣ m := by
      intro h
      exact hsq (by rw [pow_two]; exact mul_dvd_mul_left p h)
    have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_left m p) hk
    obtain ⟨d, s, hd, hs, heq, hw⟩ := ih m (lt_mul_of_one_lt_left hm hp.one_lt) hm
    have hpd : ¬ p ∣ d := fun h => hpm (dvd_trans h ⟨s.prod id, heq⟩)
    have hps : p ∉ s := by
      intro h
      apply hpm
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem id h) d
    refine ⟨d, insert p s, hd, ?_, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | h
      · exact ⟨hp, hp2, hpd⟩
      · exact hs q h
    · rw [prod_insert hps, id_eq, heq]
      ac_rfl
    · have hσ : σ 1 p = p + 1 := by
        rw [ArithmeticFunction.sigma_one_apply, hp.divisors]
        simp [Ne.symm hp.ne_one, add_comm]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr hpm), hσ, prod_insert hps]
      calc
        _ = p * (p + 1) * (m * σ 1 m) := by ac_rfl
        _ = _ := by rw [hw]; ac_rfl
