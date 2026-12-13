import OMAReductions.R_Erdos976_erdos_976_parts_i_R2

namespace OMA.R_Erdos976_erdos_976_parts_i_R2_H2_R1

open Polynomial Finset Real

/-- The zero frequency. Chebyshev's bound and the degree bound for roots
suffice once the interval lies above the absolute leading coefficient. -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ D N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := ((Nat.primesLE (2 ^ (n+1))).filter (fun p => 2 ^ n < p)).sigma
        (fun p => (range p).filter (fun m : ℕ => (p : ℤ) ∣ f.eval (m : ℤ)))
      (n : ℝ) * S.card ≤ D * (2 : ℝ)^n

/-- A one-sided power saving for complete root sums at low nonzero
frequencies. The interval has scale 2^(k+j), the saving is 2^j. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ B C N : ℕ, 0 < B ∧ ∀ k j : ℕ, N ≤ k → B * j ≤ k →
      let S := ((Nat.primesLE (2 ^ (k+j+1))).filter (fun p => 2 ^ (k+j) < p)).sigma
        (fun p => (range p).filter (fun m : ℕ => (p : ℤ) ∣ f.eval (m : ℤ)))
      ∀ h : ℤ, h ≠ 0 → h.natAbs ≤ 2 ^ j →
        (k : ℝ) * (∑ z ∈ S, cos ((h : ℝ) * (2 * π * z.2 / z.1))) ≤ C * (2 : ℝ)^k

lemma energy {α : Type} (S : Finset α) (x : α → ℝ) (L : ℕ) (K M : ℝ)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hc : ∀ h : ℤ, h ≠ 0 → h.natAbs ≤ L →
      K * (∑ z ∈ S, cos ((h : ℝ) * x z)) ≤ M) :
    K * (∑ z ∈ S, (∑ a ∈ range L, cos (a * x z))^2) ≤
      (L : ℝ) * (K * S.card + L * M) := by
  calc
    _ ≤ K * (∑ z ∈ S, ∑ a ∈ range L, ∑ b ∈ range L,
        cos (((a : ℤ) - b : ℤ) * x z)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      refine sum_le_sum fun z _ => ?_
      simp only [Int.cast_sub, Int.cast_natCast, sub_mul, cos_sub, sum_add_distrib,
        ← mul_sum, ← sum_mul]
      nlinarith [sq_nonneg (∑ a ∈ range L, sin (a * x z))]
    _ = ∑ a ∈ range L, ∑ b ∈ range L,
        K * (∑ z ∈ S, cos (((a : ℤ) - b : ℤ) * x z)) := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun a _ => by rw [sum_comm, mul_sum]
    _ ≤ ∑ a ∈ range L, ∑ b ∈ range L,
        ((if a = b then K * S.card else 0) + M) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      by_cases e : a = b
      · subst b
        simp [hM]
      · rw [if_neg e, zero_add]
        have := mem_range.mp ha
        have := mem_range.mp hb
        exact hc ((a : ℤ) - b) (by omega) (by omega)
    _ = _ := by
      conv_rhs => rw [← card_range L, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a ha => ?_
      simp [sum_add_distrib, sum_ite_eq, nsmul_eq_mul, mem_range.mp ha]

theorem main : H1 → H2 → OMA.R_Erdos976_erdos_976_parts_i_R2.H2 := by
  intro h₁ h₂ f hf hd A hA
  obtain ⟨D,N,hD⟩ := h₁ f hf hd
  obtain ⟨B,C,T,hB,hC⟩ := h₂ f hf hd
  refine ⟨B,4*(8*D+C),N+T+8*A,hB,?_⟩
  intro k hk j hj hj' R hR
  have h3 : 3 ≤ j := by
    by_contra! h
    have hpow : 2^j ≤ (8 : ℕ) := Nat.pow_le_pow_right (by decide) h.le
    have := Nat.mul_le_mul_left A hpow
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h3
  let S := ((Nat.primesLE (2 ^ (k+(3+t)+1))).filter (fun p => 2 ^ (k+(3+t)) < p)).sigma
    (fun p => (range p).filter (fun m : ℕ => (p : ℤ) ∣ f.eval (m : ℤ)))
  let x : (Σ _ : ℕ, ℕ) → ℝ := fun z => 2 * π * z.2 / z.1
  have hu := energy S x (2^t) k (C * (2 : ℝ)^k) (by positivity) (by positivity)
    (fun h hn hl => hC k (3+t) (by omega) hj' h hn
      (hl.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hz : (k : ℝ) * S.card ≤ D * (2 : ℝ)^k * (8 * 2^t) := by
    have he := hD (k+(3+t)) (by omega)
    change (↑(k+(3+t)) : ℝ) * S.card ≤ _ at he
    rw [pow_add, pow_add] at he
    push_cast at he
    exact (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ k + (3 + (t : ℝ)) by
      linarith [Nat.cast_nonneg (α := ℝ) t]) (Nat.cast_nonneg S.card)).trans
        (he.trans_eq (by ring))
  choose! m hm using fun p hp => (hR p hp).2.2.2
  let g : ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p,m p⟩
  have sub : R.image g ⊆ S := by
    intro z hz'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz'
    obtain ⟨hp₁,hp₂,hp₃,-⟩ := hR p hp
    rw [mem_sigma]
    exact ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp₃,hp₁⟩,hp₂⟩,
      mem_filter.mpr ⟨mem_range.mpr (((mem_Icc.mp (hm p hp).1).2.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))).trans_lt hp₂),
        (hm p hp).2⟩⟩
  have low : (R.card : ℝ) * ((2 : ℝ)^t / 2)^2 ≤
      ∑ z ∈ S, (∑ a ∈ range (2^t), cos (a * x z))^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => sq_nonneg _))
    have inj : Function.Injective g := fun a b e => congrArg Sigma.fst e
    rw [sum_image inj.injOn, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => pow_le_pow_left₀ (by positivity) ?_ 2
    have hp' := (hR p hp).2.1
    have pp : (0 : ℝ) < p := by exact_mod_cast (hR p hp).1.pos
    calc
      _ = ∑ _a ∈ range (2^t), (1:ℝ)/2 := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := by
        refine sum_le_sum fun a ha => ?_
        change 1 / 2 ≤ cos ((a : ℝ) * (2 * π * m p / p))
        rw [← cos_pi_div_three]
        apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        rw [← mul_div_assoc, div_le_iff₀ pp]
        have hab : 6 * a * m p ≤ p := by
          apply le_trans _ hp'.le
          rw [pow_add, pow_add]
          have hma := (mem_Icc.mp (hm p hp).1).2
          calc
            _ ≤ 8 * 2^t * 2^k := Nat.mul_le_mul
              (Nat.mul_le_mul (by decide) (mem_range.mp ha).le) hma
            _ = _ := by ring
        have hab' : 6 * (a : ℝ) * m p ≤ p := by exact_mod_cast hab
        linarith only [mul_le_mul_of_nonneg_left hab' pi_pos.le]
  push_cast at hu
  have bound := (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg k)).trans hu
  have result : (k : ℝ) * R.card ≤ 4*(8*D+C)*(2:ℝ)^k := by
    apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^t)^2 by positivity)
    linarith only [bound, mul_le_mul_of_nonneg_left hz (show (0:ℝ) ≤ 2^t by positivity)]
  exact_mod_cast result

end OMA.R_Erdos976_erdos_976_parts_i_R2_H2_R1
