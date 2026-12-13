import OMAReductions.R_Erdos425_erdos_425_parts_ii_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R3_H2_R1.H1 := by
  classical
  intro n a ha han smooth
  have hn : 1 ≤ n := ha.trans han
  have nsq : n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_left n hn
  by_cases small : a^3 ≤ n^2
  · exact ⟨a, 1, mul_one _, small, by simpa using hn.trans nsq⟩
  have ex : ∃ d : ℕ, d ∣ a ∧ n ≤ d^3 := ⟨a, dvd_refl _, by omega⟩
  let u := Nat.find ex
  have hu : u ∣ a ∧ n ≤ u^3 := Nat.find_spec ex
  have minimal (d : ℕ) (hd : d ∣ a) (hc : n ≤ d^3) : u ≤ d :=
    Nat.find_min' ex ⟨hd, hc⟩
  obtain ⟨v, hv⟩ := hu.1
  refine ⟨u, v, hv.symm, ?_, ?_⟩
  · by_cases one : u = 1
    · simpa [one] using hn.trans nsq
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd one
    have hpa := hpu.trans hu.1
    have upos := Nat.pos_of_dvd_of_pos hu.1 ha
    by_cases big : n ≤ p^3
    · have eq := le_antisymm (minimal p hpa big) (Nat.le_of_dvd upos hpu)
      rw [eq]
      calc
        p^3 = p * (p*p) := by ring
        _ ≤ n * n := Nat.mul_le_mul (Nat.le_of_dvd ha hpa |>.trans han) (smooth p hp hpa)
        _ = n^2 := (sq n).symm
    obtain ⟨q, hq⟩ := hpu
    have qpos : 0 < q := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq p hq.symm) upos
    have lt : q < u := by
      rw [hq]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt qpos
    have qsmall : q^3 ≤ n := by
      by_contra! h
      exact lt.not_ge (minimal q ((dvd_of_mul_left_eq p hq.symm).trans hu.1) h.le)
    rw [hq, mul_pow, sq]
    exact Nat.mul_le_mul (le_of_not_ge big) qsmall
  · apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * v^3 ≤ u^3 * v^3 := Nat.mul_le_mul_right _ hu.2
      _ = a^3 := by rw [← mul_pow, ← hv]
      _ ≤ n^3 := Nat.pow_le_pow_left han _
      _ = n * n^2 := by ring
