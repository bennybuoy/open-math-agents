import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R2

/-!
Following Alford, Granville and Pomerance, Section 4, average over multipliers
before extracting a product-one subsequence. Only the units modulo L enter
the group estimate, since every selected prime is already one modulo k.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2_H1_R1

open Filter Finset

/-- Count shifted primes across multipliers coprime to a modulus of small exponent.
The density condition uses only powers and a factorial. -/
def H1 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ (L e b N t : ℕ) (K : Finset ℕ) (D : ℕ → Finset ℕ),
    0 < L ∧ 0 < e ∧ (∀ a : ℕ, a.Coprime L → a^e ≡ 1 [MOD L]) ∧
    (∀ k ∈ K, 0 < k ∧ k.Coprime L ∧ ∀ d ∈ D k,
      d ∣ L ∧ (k*d+1).Prime ∧ k*d+1 ≤ b ∧ (k*d+1).Coprime L) ∧
    K.card * N < ∑ k ∈ K, (D k).card ∧
    0 < b ∧ ((b^t : ℕ) : ℝ) ≤ X ∧
    e * (1 + Nat.log 2 L) + 2 ≤ t ∧ t ≤ N ∧
    X^(2/7 : ℝ) * (N : ℝ)^(e * (1 + Nat.log 2 L)) * (t.factorial : ℝ) <
      ((N+1-t : ℕ) : ℝ)^t

/-- The van Emde Boas–Kruyswijk bound for units, allowing repeated residues. -/
def H2 : Prop :=
  ∀ L e : ℕ, 0 < L → 0 < e → (∀ a : ℕ, a.Coprime L → a^e ≡ 1 [MOD L]) →
    ∀ S : Finset ℕ, (∀ a ∈ S, a.Coprime L) → e * (1 + Nat.log 2 L) < S.card →
      ∃ I ⊆ S, I.Nonempty ∧ (∏ a ∈ I, a) ≡ 1 [MOD L]

/-- Elementary bounds from the falling factorial at a fixed sample size. -/
def H3 : Prop :=
  ∀ (X : ℝ) (N n t : ℕ), 0 ≤ X → t ≤ N →
    X * (N : ℝ)^n * (t.factorial : ℝ) < ((N+1-t : ℕ) : ℝ)^t →
    X * (N.choose n : ℝ) < (N.choose t : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2.H1 := by
  intro pairs units estimate
  filter_upwards [pairs, eventually_ge_atTop (0 : ℝ)] with X hx hX
  obtain ⟨L,e,b,N,t,K,D,hL,he,exp,good,total,hb,cap,ht,hN,size⟩ := hx
  have avg : (∑ _k ∈ K, N) < ∑ k ∈ K, (D k).card := by simpa using total
  obtain ⟨k,hk,large⟩ := Finset.exists_lt_of_sum_lt avg
  obtain ⟨pos,cop,info⟩ := good k hk
  obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq large.le
  let P := A.image (fun d => k*d+1)
  have pc : P.card = N := by
    unfold P
    rw [Finset.card_image_of_injOn, card]
    intro i _ j _ eqn
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eqn)
  have facts : ∀ p ∈ P, p.Prime ∧ p ≤ b ∧ p-1 ∣ k*L ∧ p.Coprime L ∧ p ≡ 1 [MOD k] := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨dvd,pr,le,unit⟩ := info d (sub hd)
    refine ⟨pr,le,by simpa using Nat.mul_dvd_mul_left k dvd,unit,?_⟩
    exact Nat.ModEq.symm <| Nat.modEq_modulus_mul_add_iff.mpr (Nat.ModEq.refl 1)
  refine ⟨k*L,b,e * (1 + Nat.log 2 L),t,P,hb,ht,by rw [pc]; exact hN,cap,?_,?_,?_⟩
  · intro p hp
    obtain ⟨pr,le,dvd,_⟩ := facts p hp
    exact ⟨pr,le,dvd⟩
  · intro S hs big
    obtain ⟨I,hi,ne,one⟩ := units L e hL he exp S (fun p hp => (facts p (hs hp)).2.2.2.1) big
    refine ⟨I,hi,ne,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ?_⟩
    exact ⟨Nat.ModEq.prod_one (fun p hp => (facts p (hs (hi hp))).2.2.2.2),one⟩
  · rw [pc]
    exact estimate _ _ _ _ (by positivity) hN size

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2_H1_R1
