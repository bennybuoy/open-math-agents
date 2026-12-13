import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1

/-!
For a = v₂(n), truncate at a itself. The discarded product tends uniformly to
one. Indeed the range (a, C*a] contains o(a) components by prime density,
and the rest contribute at most (a+2)/(C*a) to the logarithm.
Thus a fixed multiplicative gap for the truncated product suffices.
-/

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R9

/-- Zero density of primes, in a fixed dilation of the counting interval. -/
def H1 : Prop :=
  ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ a : ℕ, A ≤ a →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ C * a) → (S.card : ℝ) ≤ ε * a

/-- Uniform abundance gap involving only exact components up to v₂(n). -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    6 ≤ padicValNat 2 n →
    (∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ padicValNat 2 n),
      (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) * Real.exp δ ≤ 2

lemma tail_bound (S : Finset ℕ) (f : ℕ → ℕ) (b : ℕ) (hb : 0 < b)
    (h : ∀ p ∈ S, b < f p) (x : ℝ) (hc : (S.card : ℝ) ≤ x * b) :
    (∏ p ∈ S, (1 + (f p : ℝ)⁻¹)) ≤ Real.exp x := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    _ ≤ ∏ _p ∈ S, Real.exp (1 / (b : ℝ)) := by
      refine prod_le_prod (fun _ _ => by positivity) ?_
      intro p hp
      have hi : (f p : ℝ)⁻¹ ≤ 1 / (b : ℝ) := by
        rw [one_div]
        exact inv_anti₀ hb' (by exact_mod_cast (h p hp).le)
      linarith [Real.add_one_le_exp (1 / (b : ℝ))]
    _ ≤ Real.exp x := by
      rw [prod_const, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ hb']
      exact hc

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R1.H2 := by
  intro density gap
  obtain ⟨δ, hd, hg⟩ := gap
  let ε := δ / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC⟩ := exists_nat_gt (2 / ε)
  have hCpos : 0 < C := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < 2 / ε) hC
  obtain ⟨A, hA⟩ := density C ε he
  refine ⟨A, ?_⟩
  intro n hn h3 ha _ _ _ _ _
  by_contra! hbig
  set a := padicValNat 2 n
  let f := fun p : ℕ => p ^ n.factorization p
  let g := fun p : ℕ => 1 + (f p : ℝ)⁻¹
  let S := n.primeFactors.filter (fun p => f p ≤ a)
  let T := n.primeFactors.filter (fun p => ¬ f p ≤ a)
  let U := T.filter (fun p => f p ≤ C * a)
  let V := T.filter (fun p => ¬ f p ≤ C * a)
  have hu : (U.card : ℝ) ≤ ε * a := by
    refine hA a hbig.le U ?_
    intro p hp
    obtain ⟨ht, hle⟩ := mem_filter.mp hp
    have hm := (mem_filter.mp ht).1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    exact ⟨hpr, (Nat.le_self_pow hpos.ne' p).trans hle⟩
  have hv : (V.card : ℝ) ≤ ε * ((C * a : ℕ) : ℝ) := by
    have hcard : V.card ≤ a + 2 :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_primeFactors_le hn))
    have hle : (V.card : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : V.card ≤ 2 * a)
    rw [Nat.cast_mul, ← mul_assoc, mul_comm ε]
    exact hle.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hC).le (by positivity))
  have bu : (∏ p ∈ U, g p) ≤ Real.exp ε :=
    tail_bound U f a (by omega) (fun p hp =>
      not_le.mp (mem_filter.mp (mem_filter.mp hp).1).2) ε hu
  have bv : (∏ p ∈ V, g p) ≤ Real.exp ε :=
    tail_bound V f (C * a) (Nat.mul_pos hCpos (by omega))
      (fun p hp => not_le.mp (mem_filter.mp hp).2) ε hv
  have gp : ∀ p : ℕ, 0 < g p := by intro p; unfold g; positivity
  have split : (∏ p ∈ S, g p) * ((∏ p ∈ U, g p) * ∏ p ∈ V, g p) = 2 := by
    unfold U V
    rw [prod_filter_mul_prod_filter_not]
    unfold S T
    rw [prod_filter_mul_prod_filter_not]
    exact prod_one_add_inv_eq_two hn
  have hs : 0 < ∏ p ∈ S, g p := prod_pos fun p _ => gp p
  have contra : (2 : ℝ) < 2 := by
    calc
      (2 : ℝ) = _ := split.symm
      _ ≤ (∏ p ∈ S, g p) * (Real.exp ε * Real.exp ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul bu bv
          (prod_nonneg fun p _ => (gp p).le) (Real.exp_pos _).le) hs.le
      _ < (∏ p ∈ S, g p) * Real.exp δ := by
        rw [← Real.exp_add]
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by unfold ε; linarith)) hs
      _ ≤ 2 := hg n hn h3 ha
  exact lt_irrefl _ contra

end OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1
