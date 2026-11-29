import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2

/-! Count odd prime factors of the successor product with multiplicity. -/

open scoped BigOperators

private def weight (n : ℕ) := (n.primeFactorsList.filter (· != 2)).length

private lemma weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight (a*b) = weight a + weight b := by
  simpa [weight] using ((Nat.perm_primeFactorsList_mul ha hb).filter (· != 2)).length_eq

private lemma weight_prod (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ S, f p ≠ 0) :
    weight (∏ p ∈ S, f p) = ∑ p ∈ S, weight (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert p S hp ih =>
    have hs : ∀ x ∈ S, f x ≠ 0 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hp, Finset.sum_insert hp, weight_mul (h p (by simp))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private lemma card_bound (l : List ℕ) :
    l.toFinset.card ≤ (l.filter (· != 2)).length + 1 := by
  have hs : l.toFinset ⊆ insert 2 (l.filter (· != 2)).toFinset := by
    intro x hx
    by_cases h : x = 2 <;> simp_all
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_insert_le 2 (l.filter (· != 2)).toFinset
  have h₃ := List.toFinset_card_le (l.filter (· != 2))
  omega

private lemma terminal_of_zero (p : ℕ) (h : weight (p+1) = 0) :
    ∃ m : ℕ, p+1 = 2^m := by
  have hf : ((p+1).primeFactorsList.filter (· != 2)) = [] := List.length_eq_zero_iff.mp h
  have hall : ∀ x ∈ (p+1).primeFactorsList, x = 2 := by
    intro x hx
    by_contra hn
    have : x ∈ ((p+1).primeFactorsList.filter (· != 2)) := by simp [hx, hn]
    simp [hf] at this
  refine ⟨(p+1).primeFactorsList.length, ?_⟩
  have he := congrArg List.prod (List.eq_replicate_of_mem hall)
  simpa [Nat.prod_primeFactorsList] using he

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro S q e k hq hp hd r hr
  have hs : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).ne_zero
  have hz := Finset.prod_ne_zero_iff.mpr hs
  have hqz := pow_ne_zero e hq.ne_zero
  have htz : (2:ℕ)^k ≠ 0 := by positivity
  have hm := ((Nat.primeFactorsList_sublist_of_dvd hd
    (mul_ne_zero (mul_ne_zero htz hqz) hz)).filter (· != 2)).length_le
  change weight _ ≤ weight _ at hm
  rw [weight_prod S (fun p => 1+p) (by intros; omega), weight_mul (mul_ne_zero htz hqz) hz,
    weight_mul htz hqz, weight_prod S (fun p => p) hs] at hm
  have ht : weight (2^k) = 0 := by simp [weight, Nat.prime_two.primeFactorsList_pow]
  have hqe : weight (q^e) ≤ e := by
    simpa [weight, hq.primeFactorsList_pow] using
      (List.length_filter_le (· != 2) (List.replicate e q))
  have hps : (∑ p ∈ S, weight p) ≤ S.card := by
    calc
      _ ≤ ∑ _p ∈ S, 1 := Finset.sum_le_sum fun p h => by
        simp [weight, Nat.primeFactorsList_prime (hp p h)]
        exact List.length_filter_le _ [p]
      _ = _ := by simp
  let T := fun p : ℕ => ∃ m : ℕ, p+1 = 2^m
  have lower : ∀ p ∈ S.erase r, 1 ≤ weight (1+p) + (if T p then 1 else 0) := by
    intro p _
    by_cases h : T p
    · simp [h]
    · have hn : weight (p+1) ≠ 0 := fun hz => h (terminal_of_zero p hz)
      rw [Nat.add_comm 1 p]
      omega
  have hl := Finset.sum_le_sum lower
  rw [Finset.sum_add_distrib] at hl
  have hcard : (S.erase r).card + 1 = S.card := Finset.card_erase_add_one hr
  have hsum := Finset.sum_erase_add S (fun p => weight (1+p)) hr
  have hfilter : ((S.erase r).filter T).card ≤ (S.filter T).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole] at hl
  have hlNat : (S.erase r).card ≤ (∑ p ∈ S.erase r, weight (1+p)) + ((S.erase r).filter T).card := by exact_mod_cast hl
  have hc := card_bound (r+1).primeFactorsList
  change (r+1).primeFactors.card ≤ weight (r+1) + 1 at hc
  rw [Nat.add_comm r 1] at hc
  change (r+1).primeFactors.card ≤ (S.filter T).card + e + 2
  rw [Nat.add_comm r 1]
  omega
