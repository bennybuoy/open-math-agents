import OMAReductions.R_Erdos408_erdos_408_parts_ii_R2_H2_R1

namespace OMA.E408Weight

private def weight (p : ℕ) : ℕ :=
  if h : 2 < p then
    (((p - 1).primeFactorsList.attach).map fun q => weight q.val).sum
  else 1
termination_by p
decreasing_by
  have := Nat.le_of_mem_primeFactorsList q.property
  omega

private def A (n : ℕ) := (n.primeFactorsList.map weight).sum

private lemma add (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    A (a * b) = A a + A b := by
  simpa [A] using ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map weight).sum_eq

private lemma two : A 2 = 1 := by
  simp [A, Nat.primeFactorsList_two]
  rw [weight]
  simp

private lemma prime (p : ℕ) (hp : Nat.Prime p) (h : 2 < p) : A p = A (p - 1) := by
  simp only [A, Nat.primeFactorsList_prime hp, List.map_singleton, List.sum_singleton]
  rw [weight, dif_pos h]
  simp

private lemma drop (n : ℕ) (hn : 0 < n) :
    A n = A n.totient + if 2 ∣ n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he]
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 from he)
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hi := ih m (by nlinarith [hp.two_le]) hm
    have ht := Nat.totient_pos.mpr hm
    simp only [add p m hp.pos hm, Nat.prime_two.dvd_mul]
    by_cases hd : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd, add p _ hp.pos ht, hi]
      by_cases h : 2 ∣ m
      · simp [h, Nat.add_assoc]
      · have h' : ¬ 2 ∣ p := fun e => h (dvd_trans e hd)
        simp [h, h']
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, add _ _ (by have := hp.two_le; omega) ht]
    by_cases h : p = 2
    · subst p
      have h1 : A 1 = 0 := by simp [A]
      simp [two, h1, hi, hd, Nat.add_comm]
    have h' : ¬ 2 ∣ p := fun e => h ((Nat.dvd_prime hp).mp e |>.resolve_left (by decide)).symm
    rw [prime p hp (by have := hp.two_le; omega), hi]
    simp [h', Nat.add_assoc]

end OMA.E408Weight

open OMA.E408Weight

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R2_H2_R1.H1 := by
  let B (n : ℕ) := A n + if n = 1 ∨ 2 ∣ n then 0 else 1
  refine ⟨A, B, two, add, prime, by simp [B, A], ?_, ?_⟩
  · intro n hn
    by_cases h : n = 2
    · simp [h, B, Nat.totient_two, two, show A 1 = 0 by simp [A]]
    have he := even_iff_two_dvd.mp (Nat.totient_even (show 2 < n by omega))
    have h1 : n ≠ 1 := by omega
    simp only [B, drop n (by omega), he, h1, or_true, false_or, if_true, Nat.add_zero]
    split <;> omega
  · intro n _
    unfold B
    split <;> omega
