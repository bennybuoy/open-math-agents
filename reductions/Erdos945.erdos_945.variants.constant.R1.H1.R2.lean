import OMAReductions.R_Erdos945_erdos_945_variants_constant_R1

namespace OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R2

open Finset

/-- Elementary sieve. The union bound costs at most 12k from the reciprocal
squares (separate 2 and telescope from 3), plus at most k+3 rounding errors. -/
def H1 : Prop := ∀ n k : ℕ, 4 ≤ k →
  2*k ≤ ((Ioc n (n + 16*k)).filter fun q =>
    ∀ p ∈ range (k+5), Nat.Prime p → ¬ p*p ∣ q).card

/-- Large-square tail. Bound the number of primes for which the quotient
changes across the interval. No sieving condition on the multiples is imposed. -/
def H2 : Prop := ∃ A D : ℕ, 4 ≤ D ∧ ∀ m n : ℕ, n ≤ 2^m →
  let k := D*(m+1)^A
  ((Ioc (k+4) (n + 16*k)).filter fun p =>
    Nat.Prime p ∧ n / (p*p) < (n + 16*k) / (p*p)).card < 2*k

theorem main : H1 → H2 → OMA.R_Erdos945_erdos_945_variants_constant_R1.H1 := by
  rintro sieve ⟨A, D, hD, tail⟩
  refine ⟨A, 16*D, ?_⟩
  intro m n hn
  rw [Nat.mul_assoc]
  let k := D*(m+1)^A
  have hk : 4 ≤ k := hD.trans (Nat.le_mul_of_pos_right _ (by positivity))
  let S := (Ioc n (n + 16*k)).filter fun q =>
    ∀ p ∈ range (k+5), Nat.Prime p → ¬ p*p ∣ q
  let T := (Ioc (k+4) (n + 16*k)).filter fun p =>
    Nat.Prime p ∧ n / (p*p) < (n + 16*k) / (p*p)
  have hs : 2*k ≤ S.card := sieve n k hk
  have ht : T.card < 2*k := tail m n hn
  by_contra bad
  have witness (q : ℕ) (hq : q ∈ S) : ∃ p ∈ T, q = (n + 16*k) / (p*p) * (p*p) := by
    obtain ⟨hi, clean⟩ := mem_filter.mp hq
    obtain ⟨lo, up⟩ := mem_Ioc.mp hi
    have ns : ¬ Squarefree q := fun sq => bad ⟨q, lo, up, sq⟩
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p, hp, d⟩ := ns
    have large : k+4 < p := by
      by_contra! h
      exact clean p (mem_range.mpr (by omega)) hp d
    have wide : 16*k < p*p := by nlinarith [Nat.mul_le_mul large.le large.le]
    have pos : 0 < p*p := by omega
    obtain ⟨a, ha⟩ := d
    have eq : (n + 16*k) / (p*p) = a := by
      apply Nat.div_eq_of_lt_le
      · simpa [Nat.mul_comm, ha] using up
      · rw [Nat.succ_mul a, Nat.mul_comm a]
        omega
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨large, (Nat.le_of_dvd (by omega) (dvd_mul_right p p |>.trans (show p*p ∣ q from ⟨a, ha⟩))).trans up⟩, hp, ?_⟩, ?_⟩
    · rw [eq, Nat.div_lt_iff_lt_mul pos, Nat.mul_comm a, ← ha]
      exact lo
    · rw [eq, Nat.mul_comm a, ha]
  have sub : S ⊆ T.image (fun p => (n + 16*k) / (p*p) * (p*p)) := by
    intro q hq
    obtain ⟨p, hp, e⟩ := witness q hq
    exact mem_image.mpr ⟨p, hp, e.symm⟩
  exact (not_le_of_gt ht) (hs.trans ((card_le_card sub).trans card_image_le))

end OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R2
