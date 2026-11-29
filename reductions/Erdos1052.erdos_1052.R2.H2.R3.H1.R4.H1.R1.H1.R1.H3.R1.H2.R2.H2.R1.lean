import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R2

/-! Separate the odd balance from the valuation budget for paired Mersenne primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R2_H2_R1

open scoped Classical

-- Parametrize the paired primes by distinct prime Mersenne exponents.
-- Taking the valuation and odd part separates the two balance constraints.
def H1 : Prop :=
  ∀ (A B : ℕ) (P : Finset ℕ), 0 < A → 0 < B →
    let Q := P.image (fun p => (1+p)/2)
    (∀ p ∈ P, let q := (1+p)/2
      1+p = 2*q ∧ 3 < q ∧ q.Prime ∧ ordCompl[2] (1+q) = 1) →
    A * (∏ q ∈ Q, (2*(1+q))) = B * ∏ p ∈ P, p →
    (∀ p ∈ P, p.Prime ∧ 2 < p) →
    ∃ E : Finset ℕ, E.card = P.card ∧ (∀ e ∈ E, e.Prime) ∧
      P = E.image (fun e => 2^(e+1)-3) ∧ Q = E.image (fun e => 2^e-1) ∧
      A.factorization 2 + (∑ e ∈ E, (e+1)) = B.factorization 2 ∧
      ordCompl[2] A = ordCompl[2] B * ∏ e ∈ E, (2^(e+1)-3)

-- Bound prime exponent sets subject to the additive valuation budget and
-- the odd-part factorization. The residual quotient is eliminated.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (t d : ℕ) (T E : Finset ℕ),
      let a := 4*t+2
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let A := u * ∏ r ∈ T, (1+r)
      let B := (2*b) * ∏ r ∈ T, r
      let P := E.image (fun e => 2^(e+1)-3)
      let Q := E.image (fun e => 2^e-1)
      let V := T ∪ P ∪ Q
      (∀ e ∈ E, e.Prime) →
      A.factorization 2 + (∑ e ∈ E, (e+1)) = B.factorization 2 →
      ordCompl[2] A = ordCompl[2] B * ∏ e ∈ E, (2^(e+1)-3) →
      Disjoint T (P ∪ Q) → Disjoint P Q → 5 ≤ a → 4 ≤ V.card →
      V ⊆ Finset.Icc 3 u → (∀ p ∈ V, p.Prime ∧ ¬ p ∣ b) →
      (∀ p ∈ P, orderOf (2 : ZMod p) = d ∧ p ∣ 2^(2*t+1)+1+2^(t+1) ∧
        ((1+p)/2) % 3 = 1 ∧ ((1+p)/2) % 8 = 7) →
      E.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R2.H2 := by
  classical
  intro encode bound c hc hpow
  obtain ⟨K, hK⟩ := bound c hc hpow
  refine ⟨K, ?_⟩
  intro t d T a b u M P Q V hM hT hPQ ha hcard hsub hprime hpairs hbal
  have inP : ∀ p ∈ P, p ∈ V := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have inQ : ∀ q ∈ Q, q ∈ V := fun q hq => Finset.mem_union_right _ hq
  have posU : 0 < u := Finset.prod_pos fun p _ => by omega
  have posB : 0 < b := mul_pos (by positivity) (by obtain ⟨k, hk⟩ := hc; omega)
  have posT : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => by
    have := (Finset.mem_Icc.mp (hsub (Finset.mem_union_left _
      (Finset.mem_union_left P hr)))).1
    omega
  rw [hM] at hbal
  obtain ⟨E, hcount, hexp, hP, hQ, hval, hodd⟩ :=
    encode (u * ∏ r ∈ T, (1+r)) ((2*b) * ∏ r ∈ T, r) P
      (mul_pos posU (Finset.prod_pos fun r _ => by omega)) (by positivity)
      (by
        intro p hp
        obtain ⟨_, _, he, _, hq, _, _, ho⟩ := hpairs p hp
        exact ⟨he, hq, (hprime _ (inQ _ (Finset.mem_image_of_mem _ hp))).1, ho⟩)
      hbal (by
        intro p hp
        exact ⟨(hprime p (inP p hp)).1, (Finset.mem_Icc.mp (hsub (inP p hp))).1⟩)
  rw [← hcount]
  apply hK t d T E hexp hval hodd
  · simpa only [← hP, ← hQ] using hT
  · simpa only [← hP, ← hQ] using hPQ
  · exact ha
  · simpa only [← hP, ← hQ] using hcard
  · simpa only [← hP, ← hQ] using hsub
  · simpa only [← hP, ← hQ] using hprime
  · intro p hp
    obtain ⟨hd, hf, _, _, _, h8, h3, _⟩ := hpairs p (hP ▸ hp)
    exact ⟨hd, hf, h3, h8⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R2_H2_R1
