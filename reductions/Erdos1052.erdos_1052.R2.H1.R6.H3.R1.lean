import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R6

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R6_H3_R1

open Finset

/-- Elementary tail estimate, independent of primality. Induct on the set,
using m ≤ x i and 1 ≤ x i to absorb the two error terms. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (x : ℕ → ℕ) (m : ℕ), 0 < m → (∀ i ∈ s, m ≤ x i) →
    m * (∏ i ∈ s, (1 + x i)) ≤ (m + 2 ^ s.card - 1) * ∏ i ∈ s, x i

/-- Bound only the number of distinct bases in the odd-cardinality branch. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 0 →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd n.primeFactors.card → n.primeFactors.card ≤ k

/-- Peeling a small component changes the rational target but keeps its
numerator and denominator uniformly bounded at each depth. -/
lemma bounded (ht : H1) (k M : ℕ) :
    ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ) (u v : ℕ),
      s.card ≤ k → (∀ i ∈ s, 0 < x i) → 0 < u → u ≤ M → v ≤ M →
      u * (∏ i ∈ s, (1 + x i)) = v * (∏ i ∈ s, x i) →
      (∏ i ∈ s, x i) ≤ B := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, ?_⟩
    intro s x u v hs _ _ _ _ _
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
  | succ k ih =>
    let m := M * 2 ^ (k + 1) + 1
    obtain ⟨B, hB⟩ := ih (M * (1 + m))
    refine ⟨m * B + 1, ?_⟩
    intro s x u v hs hx hu hum hvm he
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have hp : 0 < ∏ i ∈ s, x i := prod_pos hx
    have huv : u < v := by
      have hlt : (∏ i ∈ s, x i) < ∏ i ∈ s, (1 + x i) :=
        prod_lt_prod_of_nonempty hx (fun i _ => by omega) hne
      exact lt_of_mul_lt_mul_right (he ▸ Nat.mul_lt_mul_of_pos_left hlt hu :
        u * (∏ i ∈ s, x i) < v * (∏ i ∈ s, x i)) (by omega)
    have small : ∃ i ∈ s, x i < m := by
      by_contra! hall
      have ht' := Nat.mul_le_mul_left u (ht s x m (by unfold m; omega) hall)
      rw [mul_left_comm u m, he, ← mul_assoc, ← mul_assoc] at ht'
      have hc := Nat.le_of_mul_le_mul_right ht' hp
      have hd := Nat.mul_le_mul hum (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
      have hv := Nat.mul_le_mul_left m (show u + 1 ≤ v from huv)
      have hl := Nat.mul_le_mul_left u (Nat.sub_le (m + 2 ^ s.card) 1)
      rw [mul_add, mul_one, mul_comm m u] at hv
      rw [mul_add] at hl
      unfold m at *
      omega
    obtain ⟨i, hi, hi'⟩ := small
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase s x hi, ← mul_assoc, ← mul_assoc] at he
    have hb := hB (s.erase i) x (u * (1 + x i)) (v * x i)
      (by rw [card_erase_of_mem hi]; omega)
      (fun j hj => hx j (mem_of_mem_erase hj)) (by positivity)
      (Nat.mul_le_mul hum (by omega)) (Nat.mul_le_mul hvm (by omega)) he
    rw [← mul_prod_erase s x hi]
    exact (Nat.mul_le_mul hi'.le hb).trans (Nat.le_succ _)

lemma mod_prod {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD 3]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [MOD 3] := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Nat.ModEq.refl 1
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma odd_count {n : ℕ} (hn : n ≠ 0) (h3 : ¬ 3 ∣ n)
    (he : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    Odd n.primeFactors.card := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn
  have h1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≡ 1 [MOD 3] := by
    intro p hp
    have ha : ¬ 3 ∣ p ^ n.factorization p := by
      apply mt (fun h => dvd_trans h (dvd_prod_of_mem (fun q => q ^ n.factorization q) hp))
      rwa [hprod]
    have hb : ¬ 3 ∣ 1 + p ^ n.factorization p := by
      intro h
      have hd := dvd_trans h (dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
      rw [he] at hd
      exact h3 ((Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide))
    change _ % 3 = 1
    omega
  have ha := mod_prod h1
  have hb := mod_prod (s := n.primeFactors) (f := fun p => 1 + p ^ n.factorization p) (g := fun _ => 2) (fun p hp => (Nat.ModEq.refl 1).add (h1 p hp))
  rw [hprod, prod_const_one] at ha
  rw [he, prod_const] at hb
  have hc : 2 ^ n.primeFactors.card ≡ 2 [MOD 3] := hb.symm.trans (ha.mul_left 2)
  rcases Nat.even_or_odd n.primeFactors.card with ⟨k, hk⟩ | h
  · rw [hk, ← two_mul, pow_mul] at hc
    have hd := ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k).symm.trans hc
    rw [one_pow] at hd
    exact absurd hd (by decide)
  · exact h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R6.H3 := by
  rintro ht ⟨k, hk⟩
  obtain ⟨B, hB⟩ := bounded ht k 2
  refine ⟨B, ?_⟩
  intro n hn h3 hev ha hs he _ _ _
  have hp : ∀ p ∈ n.primeFactors, 0 < p ^ n.factorization p :=
    fun p h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  apply le_trans _ (hB n.primeFactors (fun p => p ^ n.factorization p) 1 2
    (hk n hn h3 ha hev hs (odd_count hn.2.ne' h3 he)) hp (by decide) (by decide)
    le_rfl (by rw [one_mul, he, OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne']))
  exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _) (fun p h _ => hp p h)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R6_H3_R1
