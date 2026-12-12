import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1

open Finset Filter

private lemma growth (m a n t : ℕ) (hnt : n ≤ t) (hm : a*t + t ≤ m) :
    a^(t-n) * m.choose n ≤ m.choose t := by
  induction t, hnt using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.mul_succ] at hm
    have prev := ih (by omega)
    rw [Nat.succ_sub hj, pow_succ, mul_right_comm]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [Nat.choose_succ_right_eq, Nat.mul_assoc]
    exact Nat.mul_le_mul prev (by rw [Nat.mul_succ]; omega)

/-- AGP prime production in divisor coordinates. The exponent E controls the
units modulo L. The parameter a measures the number of choices per position
after reserving t divisors. -/
def H1 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ (k L E b t a : ℕ) (D : Finset ℕ),
    0 < k ∧ 0 < L ∧ 0 < E ∧ 0 < b ∧ k.Coprime L ∧
    (∀ u : ℕ, u.Coprime L → u ^ E ≡ 1 [MOD L]) ∧
    (∀ d ∈ D, d ∣ L ∧ (k*d+1).Prime ∧ k*d+1 ≤ b ∧ (k*d+1).Coprime L) ∧
    a*t + t ≤ D.card ∧ E * (1 + L.log2) + 2 ≤ t ∧
    ((b^t : ℕ) : ℝ) ≤ X ∧ X^(2/7 : ℝ) < (a : ℝ)^(t - E * (1 + L.log2))

/-- A loose Davenport constant bound for the unit group modulo L.
Distinct natural numbers may represent repeated residues. -/
def H2 : Prop :=
  ∀ (L E : ℕ), 0 < L → 0 < E →
    (∀ u : ℕ, u.Coprime L → u ^ E ≡ 1 [MOD L]) →
    ∀ S : Finset ℕ, (∀ u ∈ S, u.Coprime L) → E * (1 + L.log2) < S.card →
      ∃ I ⊆ S, I.Nonempty ∧ (∏ u ∈ I, u) ≡ 1 [MOD L]

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1.H1 := by
  intro primes groupBound
  filter_upwards [primes] with X hx
  obtain ⟨k,L,E,b,t,a,D,hk,hL,hE,hb,cop,exp,hd,size,ht,cap,gap⟩ := hx
  let n := E * (1 + L.log2)
  let P := D.image (fun d => k*d+1)
  have card : P.card = D.card := by
    apply card_image_of_injOn
    intro d _ e _ he
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel he)
  rw [← card] at size
  have nt : n ≤ t := by unfold n; omega
  have tm : t ≤ P.card := by omega
  refine ⟨k*L,b,n,t,P,hb,ht,tm,cap,?_,?_,?_⟩
  · intro p hp
    obtain ⟨d,hdD,rfl⟩ := mem_image.mp hp
    obtain ⟨div,pr,bd,_⟩ := hd d hdD
    exact ⟨pr,bd,by simpa using Nat.mul_dvd_mul_left k div⟩
  · intro S sub big
    have units : ∀ u ∈ S, u.Coprime L := by
      intro u hu
      obtain ⟨d,h,rfl⟩ := mem_image.mp (sub hu)
      exact (hd d h).2.2.2
    obtain ⟨I,hi,ne,one⟩ := groupBound L E hL hE exp S units big
    refine ⟨I,hi,ne,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨?_,one⟩⟩
    apply Nat.ModEq.prod_one
    intro u hu
    obtain ⟨d,_,rfl⟩ := mem_image.mp (sub (hi hu))
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_left 1 (k*d))).mpr
      (by simpa using dvd_mul_right k d)).symm
  · have pos : 0 < (P.card.choose n : ℝ) := by
      exact_mod_cast Nat.choose_pos (nt.trans tm)
    apply (mul_lt_mul_of_pos_right gap pos).trans_le
    exact_mod_cast growth P.card a n t nt size

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1
