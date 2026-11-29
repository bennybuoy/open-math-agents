import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1

/-- Bound the number of prime-power components whose successors are multiples of q. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ C : ℕ, ∀ n q k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    q ∣ 2 ^ b + 1 → ¬ q ∣ b → 0 < k → padicValNat 2 n = q ^ k * b →
    (n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p)).card ≤ C

/-- Bound the contribution from any single prime-power component. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ D : ℕ, ∀ n q k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    q ∣ 2 ^ b + 1 → ¬ q ∣ b → 0 < k → padicValNat 2 n = q ^ k * b →
    ∀ p ∈ n.primeFactors, padicValNat q (1 + p ^ n.factorization p) ≤ D

lemma product_bound {q D : ℕ} [Fact q.Prime] (f : ℕ → ℕ) (s : Finset ℕ)
    (hpos : ∀ p, f p ≠ 0) (h : ∀ p ∈ s, padicValNat q (f p) ≤ D) :
    padicValNat q (∏ p ∈ s, f p) ≤ (s.filter (fun p => q ∣ f p)).card * D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hsingle := h p (Finset.mem_insert_self p s)
    rw [Finset.prod_insert hp, padicValNat.mul (hpos p) (Finset.prod_ne_zero_iff.mpr
      (fun x _ => hpos x))]
    by_cases hd : q ∣ f p
    · simp [Finset.filter_insert, hd, hp, Nat.add_mul] at *
      omega
    · simp [Finset.filter_insert, hd, padicValNat.eq_zero_of_not_dvd hd, hs]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2.H2 := by
  intro hc hd b
  obtain ⟨C, hC⟩ := hc b
  obtain ⟨D, hD⟩ := hd b
  refine ⟨C * D, ?_⟩
  intro n q k hn hq hne hdiv hfree hk he
  have : Fact q.Prime := ⟨hq⟩
  have hcount := hC n q k hn hq hne hdiv hfree hk he
  have hbound := product_bound (fun p => 1 + p ^ n.factorization p) n.primeFactors
    (fun p => by positivity) (hD n q k hn hq hne hdiv hfree hk he)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    padicValNat.mul (by decide : 2 ≠ 0) hn.2.ne'] at hbound
  exact (Nat.le_add_left _ _).trans (hbound.trans (Nat.mul_le_mul_right D hcount))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1
