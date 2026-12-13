import OMAReductions.R_Erdos830_erdos_830_parts_i_R2

namespace OMA.R_Erdos830_erdos_830_parts_i_R2_H2_R1

open scoped ArithmeticFunction.sigma

/-- Multiplicativity with a fresh prime factor. -/
def H1 : Prop :=
  ∀ a p : ℕ, Nat.Coprime a p → p.Prime → σ 1 (a*p) = σ 1 a * (p+1)

theorem prime_extension : H1 := by
  intro a p h hp
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  have e := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ, add_comm] at e
  rw [e]

/-- For arbitrarily large deficient bases d, split d² into factors u,v
giving three primes. Here t is the proper divisor sum and k the deficiency.
The base 4 gives t=3, k=1, u=2, v=8 and primes 5,11,71. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ d t k u v p q : ℕ,
    B < d ∧ σ 1 d = d+t ∧ d = k+t ∧ 0 < k ∧
    u*v = d^2 ∧ k*p = u+t ∧ k*q = v+t ∧
    p.Prime ∧ q.Prime ∧ (p*q+p+q).Prime ∧
    d.Coprime p ∧ (d*p).Coprime q ∧ d.Coprime (p*q+p+q)

theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_i_R2.H2 := by
  intro h primes x _
  obtain ⟨d,t,k,u,v,p,q,hd,hs,he,hk,hu,hp,hq,P,Q,R,cp,cq,cr⟩ :=
    primes (x.1+x.2)
  have balance : (d+t)*(p+1)*(q+1) = d*p*q + d*(p*q+p+q) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    zify at he hu hp hq ⊢
    linear_combination -hu - v * hp - (k*p-t) * hq - (k*p*q + d + t) * he
  have lt : d*p*q < d*(p*q+p+q) := by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by have := P.pos; omega) (by omega)
  refine ⟨(d*p*q,d*(p*q+p+q)), ?_, ?_⟩
  · change IsAmicable _ _
    constructor
    · rw [h _ _ cq Q, h _ _ cp P, hs, balance]
    · rw [h _ _ cr R, hs, ← balance]
      ring
    · exact lt.ne
  · change x.1+x.2 < d*p*q + d*(p*q+p+q)
    have := Nat.mul_le_mul_left d (show 1 ≤ p*q+p+q by have := P.pos; omega)
    omega

end OMA.R_Erdos830_erdos_830_parts_i_R2_H2_R1
