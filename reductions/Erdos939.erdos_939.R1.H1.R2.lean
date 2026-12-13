import OMAReductions.R_Erdos939_erdos_939_R1

namespace OMA.R_Erdos939_erdos_939_R1_H1_R2

/-- The four possible least exponents in each residue class modulo four. -/
def H1 : Prop :=
  ∀ u v w z : ℕ, (4 : ℕ).Full (u^4 * v^5 * w^6 * z^7)

/-- Seek a primitive point on a cubic using the odd largest term s
and the difference t of the summands. -/
def H2 : Prop :=
  ∃ s t u v w z : ℕ, Odd s ∧ Odd t ∧ t < s ∧ s.Coprime t ∧
    s^3 = s * t^2 + 4 * (u^4 * v^5 * w^6 * z^7)

lemma powers_full : H1 := by
  intro u v w z p hp
  obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have aux (x k : ℕ) (hk : 4 ≤ k) (hx : p ∣ x^k) : p^4 ∣ x^k :=
    (pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow hx) 4).trans (pow_dvd_pow x hk)
  rcases h.dvd_mul.mp hd with hd | hz
  · apply dvd_mul_of_dvd_left
    rcases h.dvd_mul.mp hd with hd | hw
    · apply dvd_mul_of_dvd_left
      rcases h.dvd_mul.mp hd with hu | hv
      · exact dvd_mul_of_dvd_left (aux u 4 le_rfl hu) _
      · exact dvd_mul_of_dvd_right (aux v 5 (by decide) hv) _
    · exact dvd_mul_of_dvd_right (aux w 6 (by decide) hw) _
  · exact dvd_mul_of_dvd_right (aux z 7 (by decide) hz) _

lemma factor_full (a b : ℕ) (hc : a.Coprime b) (hb : 0 < b)
    (hf : (4 : ℕ).Full (a*b)) : (4 : ℕ).Full a := by
  intro p hp
  obtain ⟨hprime, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hm := Nat.mem_primeFactors.mpr
    ⟨hprime, dvd_mul_of_dvd_left hd b, mul_ne_zero hn hb.ne'⟩
  exact ((Nat.Coprime.of_dvd_left hd hc).pow_left 4).dvd_of_dvd_mul_right (hf p hm)

theorem main : H1 → H2 → OMA.R_Erdos939_erdos_939_R1.H1 := by
  intro powers point
  obtain ⟨s,t,u,v,w,z,⟨i,hi⟩,⟨j,hj⟩,hlt,hc,he⟩ := point
  let a := i - j
  let b := a + t
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hs : s = a + b := by unfold b a; omega
  have hab : a.Coprime b := by
    have ht : a.Coprime t := Nat.Coprime.of_dvd_left
      (show a ∣ a * 2 from dvd_mul_right _ _) (by
        apply Nat.coprime_add_self_left.mp
        rwa [show a * 2 + t = s by unfold a; omega])
    rw [show b = t + a by unfold b; omega, Nat.coprime_add_self_right]
    exact ht
  have eq : a*b*(a+b) = u^4 * v^5 * w^6 * z^7 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    calc
      _ = s^3 - s*t^2 := by
        rw [hs, Nat.eq_sub_of_add_eq (show 4*(a*b*(a+b)) + (a+b)*t^2 = (a+b)^3 by
          unfold b; ring)]
      _ = _ := by omega
  have hf := powers u v w z
  rw [← eq] at hf
  have hc' : (a*b).Coprime (a+b) :=
    (Nat.coprime_self_add_left.mpr hab.symm).symm.mul_left
      (Nat.coprime_add_self_left.mpr hab).symm
  have hp := factor_full _ _ hc' (by omega) hf
  refine ⟨a,b,ha,hb,hab,factor_full _ _ hab hb hp,
    factor_full _ _ hab.symm ha ?_, factor_full _ _ hc'.symm (by positivity) ?_⟩
  · rwa [mul_comm]
  · rwa [mul_comm]

end OMA.R_Erdos939_erdos_939_R1_H1_R2
