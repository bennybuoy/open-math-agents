import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R2

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R2_H1_R1

/-- Prime progressions with intercept -1. The forms are admissible since
at x congruent to zero they all give -1 modulo any prime. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ x : ℕ, n < x ∧ ∀ a : ℕ, 0 < a → a ≤ n → (a*x-1).Prime

/-- The budget for the fixed factor of each offset. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → j.divisors.card * 2 ≤ j + 2

theorem divisor_budget : H2 := by
  intro j hj
  have hs : j.properDivisors ⊆ Finset.Ico 1 (j/2+1) := by
    intro d hd
    obtain ⟨hdj, hlt⟩ := Nat.mem_properDivisors.mp hd
    have hp := Nat.pos_of_dvd_of_pos hdj hj
    obtain ⟨b, hb⟩ := hdj
    have hb2 : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    have := Nat.mul_le_mul_left d hb2
    rw [← hb] at this
    exact Finset.mem_Ico.mpr ⟨hp, by omega⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Ico] at hc
  rw [← Nat.cons_self_properDivisors hj.ne', Finset.card_cons]
  omega

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R2.H1 := by
  intro primes budget K
  let F := Nat.factorial (K+12)
  let M := 2520 * F
  have hF : 0 < F := Nat.factorial_pos _
  have hM : 0 < M := by unfold M; omega
  obtain ⟨x, hx, hprime⟩ := primes (M+K)
  let t := F*x
  have ht : K < t := by
    have := Nat.mul_le_mul_right x (show 1 ≤ F from hF)
    unfold t
    omega
  have special : ∀ j : ℕ, j ∣ 2520 → ((2520/j)*t-1).Prime := by
    intro j hd
    have he : j * (2520/j*F) = M := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd]
    have ha : 0 < 2520/j*F := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ he) hM
    have hl := Nat.le_of_dvd hM (dvd_of_mul_left_eq _ he : 2520/j*F ∣ M)
    unfold t
    rw [← Nat.mul_assoc]
    exact hprime _ ha (by omega)
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro j hj
    exact special j ((by decide : ∀ i ∈ ({1,2,3,4,6,12} : Finset ℕ), i ∣ 2520) j hj)
  · intro j hj
    exact Or.inl (special j ((by decide : ∀ i ∈ ({5,10} : Finset ℕ), i ∣ 2520) j hj))
  · intro j hj hjK _
    have hd : j ∣ M := dvd_mul_of_dvd_right (Nat.dvd_factorial hj (by omega : j ≤ K+12)) _
    have hp := hprime (M/j) (Nat.div_pos (Nat.le_of_dvd hM hd) hj)
      ((Nat.div_le_self M j).trans (by omega))
    have he : j * (M/j*x-1) = 2520*t-j := by
      rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_div_cancel' hd, Nat.mul_one]
      unfold t M
      rw [Nat.mul_assoc]
    rw [← he, Nat.divisors_mul]
    apply le_trans (Finset.card_mul_le (s := j.divisors) (t := (M/j*x-1).divisors))
    simpa [hp.divisors, hp.ne_one.symm] using budget j hj

end OMA.R_Erdos647_erdos_647_variants_infinite_R2_H1_R1
