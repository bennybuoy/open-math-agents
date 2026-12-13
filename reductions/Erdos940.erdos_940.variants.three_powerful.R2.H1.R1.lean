import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2

/-! The forms x² + y² + c z² for c = 1 and 125 cover the squarefree
residue classes at 2. The second coefficient is a cube of a prime
split in the Gaussian integers. We isolate the eventual representation
theorems for these fixed forms and prove the dyadic lifting input. -/

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H1_R1
open Filter

/-- Lift an odd square from modulus eight, keeping the other terms fixed. -/
def H1 : Prop := ∀ n b : ℕ, n % 8 = (1 + b) % 8 →
  ∀ k : ℕ, ∃ x : ℕ, n ≡ x^2 + b [MOD 2^k]

/-- Squarefree part of the three squares theorem. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, Squarefree n → (∀ k : ℕ, ∃ x y z : ℕ, n ≡ x^2 + y^2 + 1*z^2 [MOD 2^k]) →
  ∃ x y z : ℕ, n = x^2 + y^2 + 1*z^2

/-- The remaining fixed ternary form on the missing progression. -/
def H3 : Prop := ∀ᶠ n : ℕ in atTop, Squarefree n → n % 8 = 7 → (∀ k : ℕ, ∃ x y z : ℕ, n ≡ x^2 + y^2 + 125*z^2 [MOD 2^k]) →
  ∃ x y z : ℕ, n = x^2 + y^2 + 125*z^2

theorem lift_odd : H1 := by
  intro n b h k
  have aux (j : ℕ) : ∃ a : ℕ, ∃ q : ℤ,
      (n : ℤ) = (2*(a : ℤ)+1)^2 + b + 8*2^j*q := by
    induction j with
    | zero =>
      refine ⟨0, (n / 8 : ℕ) - ((1+b) / 8 : ℕ), ?_⟩
      norm_num
      omega
    | succ j ih =>
      obtain ⟨a,q,hq⟩ := ih
      rcases Int.even_or_odd q with ⟨r,hr⟩ | ⟨r,hr⟩
      · refine ⟨a,r,?_⟩
        rw [hq,hr]
        ring
      · refine ⟨a + 2*2^j,r - a - 2^j,?_⟩
        rw [hq,hr]
        push_cast
        ring
  obtain ⟨a,q,hq⟩ := aux k
  refine ⟨2*a+1, Nat.modEq_iff_dvd.mpr ?_⟩
  refine ⟨-8*q,?_⟩
  push_cast
  rw [hq]
  ring

lemma pack (c n : ℕ) (hc : c = 1 ∨ c = 125)
    (h : ∃ x y z : ℕ, n = x^2 + y^2 + c*z^2) :
    ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ n = S.sum := by
  obtain ⟨x,y,z,rfl⟩ := h
  have one : Nat.Full 2 1 := by simp [Nat.Full]
  have full : Nat.Full 2 c := by
    rcases hc with rfl | rfl
    · exact one
    · intro p hp
      have hd := (Nat.mem_primeFactors.mp hp).2.1
      have he := (Nat.mem_primeFactors.mp hp).1.dvd_of_dvd_pow
        (show p ∣ 5^3 by norm_num; exact hd)
      exact (pow_dvd_pow_of_dvd he 2).trans (by decide)
  refine ⟨{x^2,y^2,c*z^2},by simp,?_,by simp [add_assoc]⟩
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl
  · simpa using OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.full_mul_square one x
  · simpa using OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.full_mul_square one y
  · exact OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.full_mul_square full z

theorem main : H1 → H2 → H3 → OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H1 := by
  intro lift h₂ h₃
  unfold H2 at h₂
  unfold H3 at h₃
  filter_upwards [h₂,h₃] with n hn hm
  intro hs
  have localize (c y z : ℕ) (h : n % 8 = (1 + (y^2 + c*z^2)) % 8) : (∀ k : ℕ, ∃ x y z : ℕ, n ≡ x^2 + y^2 + c*z^2 [MOD 2^k]) := by
    intro k
    obtain ⟨x,hx⟩ := lift n _ h k
    exact ⟨x,y,z,by rwa [add_assoc]⟩
  by_cases h : n % 8 = 7
  · exact pack 125 n (.inr rfl) (hm hs h (localize 125 1 1 h))
  apply pack 1 n (.inl rfl)
  apply hn hs
  have hn4 : ¬ 4 ∣ n := fun hd =>
    (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two hd
  have cases8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by omega
  rcases cases8 with e|e|e|e|e
  · exact localize 1 0 0 e
  · exact localize 1 1 0 e
  · exact localize 1 1 1 e
  · exact localize 1 2 0 e
  · exact localize 1 2 1 e

end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H1_R1
