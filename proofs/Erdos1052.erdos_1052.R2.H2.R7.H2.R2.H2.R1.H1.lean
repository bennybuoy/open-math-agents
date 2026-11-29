import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1

private lemma residue (n : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 1) :
    n % 3 = 1 := by
  induction n using Nat.recOnMul with
  | zero => have := h 2 Nat.prime_two (dvd_zero _); omega
  | one => decide
  | prime p hp => exact h p hp (dvd_refl _)
  | mul a b ha hb =>
    rw [Nat.mul_mod, ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _)),
      hb (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1.H1 := by
  intro t k h T ht hf hd
  have hr := residue (1 + 2 * 2^t * (2^t + 1)) (by
    intro p hp hpd
    rcases hp.dvd_mul.mp (hpd.trans hd) with hpow | hprod
    · rcases hp.dvd_mul.mp hpow with h19 | h181
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19)).mp
          (hp.dvd_of_dvd_pow h19)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 181)).mp
          (hp.dvd_of_dvd_pow h181)
        omega
    · obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprod
      rw [(Nat.prime_dvd_prime_iff_eq hp (ht q hq).1).mp hdq]
      exact (ht q hq).2)
  have period : Nat.ModEq 15 (2^t) (2^(t%4)) := by
    conv_lhs => rw [← Nat.div_add_mod t 4, pow_add, pow_mul]
    simpa using ((show Nat.ModEq 15 (2^4) 1 by decide).pow (t/4)).mul
      (Nat.ModEq.refl (2^(t%4)))
  change 2^t % 15 = 2^(t%4) % 15 at period
  have pos : 0 < (2:ℕ)^t := by positivity
  have hf' := Nat.mod_eq_zero_of_dvd hf
  rw [Nat.add_mod, Nat.mul_mod (2 * 2^t), Nat.mul_mod 2] at hf' hr
  rw [Nat.add_mod (2^t) 1] at hr
  have cases : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
  rcases cases with e | e | e | e
  all_goals first | exact e | rw [e] at period
  all_goals norm_num at period
  all_goals
    have a : 2^t % 5 = (2^t % 15) % 5 := by omega
    have b : 2^t % 3 = (2^t % 15) % 3 := by omega
    have c : (2^t - 1) % 5 = (2^t % 15 + 4) % 5 := by omega
    rw [a, c, period] at hf'
  all_goals rw [b, period] at hr
  all_goals first | exfalso; exact (by decide : ¬ _) hf' | exfalso; exact (by decide : ¬ _) hr
