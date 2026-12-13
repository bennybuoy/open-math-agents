import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R3

/-!
For a deficient base m put S = σ(m), D = 2m - S. Completing the product
in S(p+1)(q+1) = 2mpq + 2 gives
  (Dp - S)(Dq - S) = 2mS - 2D.
Thus each divisor pair gives at most one candidate prime pair. This
sufficient construction seeks two distinct primes of exponent one.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3_H2_R2

open ArithmeticFunction

/-- Evaluate the divisor sum after adjoining two fresh primes. -/
def H1 : Prop := ∀ m p q : ℕ, p.Prime → q.Prime → p < q → m.Coprime (p*q) →
  sigma 1 (m*(p*q)) = sigma 1 m * (p+1) * (q+1)

theorem extension_formula : H1 := by
  intro m p q pp pq lt cop
  have prime_sum (r : ℕ) (hr : r.Prime) : sigma 1 r = r+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i := 1) hr)
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes pp pq).mpr lt.ne),
    prime_sum p pp, prime_sum q pq]
  ring

/-- Search a single divisor a of the completed product. Its complement
and both prospective primes are determined by exact division. -/
def H2 : Prop := ∃ m a : ℕ, Odd m ∧
  let S := sigma 1 m
  let D := 2*m - S
  let N := 2*m*S - 2*D
  let b := N / a
  let p := (a+S) / D
  let q := (b+S) / D
  S < 2*m ∧ 2*D < 2*m*S ∧ a ∣ N ∧ D ∣ a+S ∧ D ∣ b+S ∧
    p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ m.Coprime (p*q)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H2 := by
  intro h hit
  obtain ⟨m,a,hm,hit⟩ := hit
  dsimp only at hit
  obtain ⟨defic,bound,ha,hp,hq,pp,pq,op,oq,lt,cop⟩ := hit
  let S := sigma 1 m
  let D := 2*m - S
  let b := (2*m*S - 2*D) / a
  let p := (a+S) / D
  let q := (b+S) / D
  have hd : D + S = 2*m := Nat.sub_add_cancel defic.le
  have pos : 0 < D := Nat.sub_pos_of_lt defic
  have ab : a*b + 2*D = 2*m*S := by
    unfold b
    rw [Nat.mul_div_cancel' ha, Nat.sub_add_cancel bound.le]
  have ap : D*p = a+S := Nat.mul_div_cancel' hp
  have bq : D*q = b+S := Nat.mul_div_cancel' hq
  have eq : S*(p+1)*(q+1) = 2*m*p*q+2 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    suffices aux : D*(S*(p+1)*(q+1)) + S*S = D*(2*m*p*q+2) + S*S from Nat.add_right_cancel aux
    calc
      D*(S*(p+1)*(q+1)) + S*S =
          D*S*p*q + S*(D*p) + S*(D*q) + (D+S)*S := by ring
      _ = D*S*p*q + S*(a+S) + S*(b+S) + (a*b+2*D) := by rw [ap,bq,hd,ab]
      _ = D*S*p*q + (a+S)*(b+S) + 2*D + S*S := by ring
      _ = D*((D+S)*p*q+2) + S*S := by rw [← ap,← bq]; ring
      _ = _ := by rw [hd]
  apply OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.excess_two_criterion.mpr
  refine ⟨m*(p*q),hm.mul (op.mul oq),?_⟩
  rw [h m p q pp pq lt cop]
  change S*(p+1)*(q+1) = _
  rw [eq]
  ring

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3_H2_R2
