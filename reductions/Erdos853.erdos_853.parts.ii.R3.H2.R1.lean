import OMAReductions.R_Erdos853_erdos_853_parts_ii_R3

namespace OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1
open Filter

/-- Cover the interior by residue classes with a small common modulus.
Both endpoints must survive every prime dividing the modulus. -/
def H1 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
    ∃ m r : ℕ, d ≤ m ∧ 2 ∣ m ∧ m ^ 4 ≤ N ∧ r < m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ r * (r + d)) ∧
      ∀ j : ℕ, 0 < j → j < d → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ r + j

/-- A local test for two linear forms of the same even slope. -/
def H2 : Prop :=
  ∀ m r d : ℕ, 2 ∣ m → (∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ r * (r + d)) →
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ (r + m*t) * (r + m*t + d)

/-- Uniform prime pairs in admissible progressions. This asks only for
simultaneous primality, with no condition on intervening integers. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ m r d : ℕ, 0 < d → d ≤ m → m ^ 4 ≤ N → r < m →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ (r + m*t) * (r + m*t + d)) →
    ∃ t : ℕ, m < r + m*t ∧ r + m*t + d ≤ N ∧
      (r + m*t).Prime ∧ (r + m*t + d).Prime

/-- Away from the modulus each form excludes at most one of three trials. -/
theorem local_test : H2 := by
  intro m r d even safe p pp
  by_cases pm : p ∣ m
  · exact ⟨0, by simpa using safe p pp pm⟩
  have step (x : ℕ) (h : p ∣ x) (k : p ∣ x + m) : False :=
    pm ((Nat.dvd_add_iff_right h).mpr k)
  have twice (x : ℕ) (h : p ∣ x) (k : p ∣ x + m*2) : False := by
    have div := (Nat.dvd_add_iff_right h).mpr k
    exact (pp.dvd_mul.mp div).elim pm (fun e => pm (dvd_trans e even))
  by_contra! bad
  have h0 := pp.dvd_mul.mp (bad 0)
  have h1 := pp.dvd_mul.mp (bad 1)
  have h2 := pp.dvd_mul.mp (bad 2)
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  rw [add_right_comm r m d] at h1
  rw [add_right_comm r (m*2) d] at h2
  rcases h0 with a | a
  · have b := h1.resolve_left (step r a)
    apply step (r+d+m) b
    simpa only [mul_two, ← add_assoc] using h2.resolve_left (twice r a)
  · have b := h1.resolve_right (step (r+d) a)
    apply step (r+m) b
    simpa only [mul_two, ← add_assoc] using h2.resolve_right (twice (r+d) a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos853_erdos_853_parts_ii_R3.H2 := by
  intro cover localTest pairs C
  filter_upwards [cover C, pairs] with N hc hp
  intro d hd he hs a _ _ _
  dsimp only
  intro ht _
  obtain ⟨m,r,dm,even,cap,rm,safe,inside⟩ := hc d hd he hs
  obtain ⟨t,lo,hi,left,right⟩ := hp m r d hd dm cap rm (localTest m r d even safe)
  refine ⟨r + m*t, by omega, hi, ?_, ?_⟩
  · intro j hj jd prime
    obtain ⟨p,pp,pm,pj⟩ := inside j hj jd
    have div : p ∣ r + m*t + j := by
      rw [add_right_comm]
      exact dvd_add pj (dvd_mul_of_dvd_left pm t)
    have eq := (Nat.prime_dvd_prime_iff_eq pp prime).mp div
    have bound := Nat.le_of_dvd (show 0 < m by omega) pm
    omega
  · simpa [Nat.primeFactorsList_prime left, Nat.primeFactorsList_prime right] using ht

end OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1
