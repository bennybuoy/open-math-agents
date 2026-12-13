import OMAReductions.R_Erdos828_erdos_828_R1

namespace OMA.R_Erdos828_erdos_828_R1_H2_R2

/-- Local completion criterion. Expand φ(pm) and cancel p - 1.
The size bound forces the quotient (m + a)/(p - 1) to be the
unique representative of -m in [1, φ(m)]. -/
def H1 : Prop :=
  ∀ (a : ℤ) (m p : ℕ), p.Prime → ¬ p ∣ m →
    0 < (m : ℤ) + a → (m : ℤ) + a ≤ ((p : ℤ) - 1) * Nat.totient m →
    (((Nat.totient (p * m) : ℤ) ∣ (p : ℤ) * m + a) ↔
      (m : ℤ) + a = ((p : ℤ) - 1) * (↑(Nat.totient m) - (m : ℤ) % (Nat.totient m : ℤ)))

/-- Open prime search on cofactors. Test just one divisor and one
candidate per m, using only φ(m). -/
def H2 : Prop :=
  ∀ a : ℤ, ¬ (a = 0 ∨ ∃ b : ℕ, 0 < b ∧ Nat.totient b ∣ b ∧ a = -(b : ℤ)) →
    ∀ B : ℕ, ∃ m : ℕ, B < m ∧ 0 < (m : ℤ) + a ∧
      let d : ℤ := (↑(Nat.totient m) - (m : ℤ) % (Nat.totient m : ℤ))
      let p : ℕ := ((m + a) / d).toNat + 1
      d ∣ (m : ℤ) + a ∧ p.Prime ∧ ¬ p ∣ m

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R1.H2 := by
  intro localCrit search a ha
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hm, hpos, hd, hp, hn⟩ := search a ha B
  let d : ℤ := (↑(Nat.totient m) - (m : ℤ) % (Nat.totient m : ℤ))
  let p : ℕ := ((m + a) / d).toNat + 1
  change d ∣ (m : ℤ) + a at hd
  change p.Prime at hp
  change ¬ p ∣ m at hn
  have ht : 0 < (Nat.totient m : ℤ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.zero_le B |>.trans_lt hm)
  have hg : 0 < d := sub_pos.mpr (Int.emod_lt_of_pos _ ht)
  have hle : d ≤ (Nat.totient m : ℤ) :=
    sub_le_self _ (Int.emod_nonneg _ ht.ne')
  have he : (m : ℤ) + a = ((p : ℤ) - 1) * d := by
    have hq := Int.ediv_nonneg hpos.le hg.le
    simp only [p, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hq,
      add_sub_cancel_right]
    exact (Int.ediv_mul_cancel hd).symm
  have hb : (m : ℤ) + a ≤ ((p : ℤ) - 1) * Nat.totient m := by
    have hprime : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
    exact he.le.trans (mul_le_mul_of_nonneg_left hle (by omega))
  refine ⟨p * m, ?_, hm.trans_le (Nat.le_mul_of_pos_left _ hp.pos)⟩
  change (Nat.totient (p * m) : ℤ) ∣ ((p * m : ℕ) : ℤ) + a
  rw [Nat.cast_mul]
  exact (localCrit a m _ hp hn hpos hb).mpr he

end OMA.R_Erdos828_erdos_828_R1_H2_R2
