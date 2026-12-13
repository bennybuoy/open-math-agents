import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R2_H2_R2.H3 := by
  refine ⟨20, ?_⟩
  intro t ht T hT
  have ht1 : 1 < t := by omega
  have bound : (t^20)^(t^3) < 2^(t^5) := by
    calc
      _ < ((2^t)^20)^(t^3) :=
        Nat.pow_lt_pow_left (Nat.pow_lt_pow_left t.lt_two_pow_self (by decide)) (by positivity)
      _ = 2^(20 * t^4) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ 2^(t^5) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show t^5 = t * t^4 by ring]
        exact Nat.mul_le_mul_right _ ht.le
  have small (n : ↥T) (p : ℕ) : n.val.factorization p < t^5 := by
    by_cases hp : p.Prime
    · obtain ⟨hn, hs, _⟩ := hT n n.property
      by_contra! h
      have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr h
      exact (hs.trans_lt bound).not_ge
        ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hn hd))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      positivity
  let f : ↥T → Fin (t^2 + 1) → Fin (t^5) :=
    fun n p => ⟨n.val.factorization p.val, small n p.val⟩
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hT a a.property).1.ne' (hT b b.property).1.ne'
    intro p
    by_cases h : p ≤ t^2
    · exact congrArg Fin.val (congrFun hab ⟨p, Nat.lt_succ_of_le h⟩)
    have zero (n : ↥T) : n.val.factorization p = 0 := by
      by_cases hp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd => h ((hT n n.property).2.2 p hp hd)
      exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [zero a, zero b]
  have hc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ← pow_mul] at hc
  apply hc.trans
  apply Nat.pow_le_pow_right (by omega)
  have h := Nat.mul_le_mul_right (t^2) ht.le
  have hpos : 0 < t^2 := by positivity
  rw [show t^3 = t * t^2 by ring]
  omega
