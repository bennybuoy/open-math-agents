import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p c hp
  let b := (p + 1) / 2
  have hb : 1 < b := by dsimp [b]; omega
  have hbp : b ≤ p := by dsimp [b]; omega
  constructor
  · intro h
    have small : ∀ d ∈ p.digits c, d < b := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hh := h i
      rw [← Nat.getD_digits c i (by omega : 2 ≤ p),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hh
      simp only [Option.getD_some] at hh
      dsimp [b]
      omega
    refine ⟨Nat.ofDigits b (p.digits c), ?_, ?_⟩
    · simpa only [Nat.ofDigits_digits] using Nat.ofDigits_monotone (p.digits c) hbp
    · rw [Nat.digits_ofDigits b hb _ small (fun hn =>
          Nat.getLast_digit_ne_zero p (Nat.digits_ne_nil_iff_ne_zero.mp hn)),
        Nat.ofDigits_digits]
  · rintro ⟨m, _, rfl⟩ r
    rw [← Nat.getD_digits _ r (by omega : 2 ≤ p),
      Nat.digits_ofDigits p (by omega) _ (fun _ hd =>
        lt_of_lt_of_le (Nat.digits_lt_base hb hd) hbp)
        (fun hn => Nat.getLast_digit_ne_zero b (Nat.digits_ne_nil_iff_ne_zero.mp hn)),
      Nat.getD_digits m r hb]
    have := Nat.mod_lt (m / b ^ r) (by omega : 0 < b)
    dsimp [b] at *
    omega
