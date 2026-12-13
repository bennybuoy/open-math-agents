import OMAReductions.R_Erdos5_erdos_5_variants_dense_R2

namespace OMA.R_Erdos5_erdos_5_variants_dense_R2_H2_R1
open Finset Nat
open scoped Classical

/-- Group ordered congruent pairs by their common remainder. -/
def H1 : Prop :=
  ∀ (W : ℕ) (P : Finset ℕ), (∑ p ∈ P, (P.filter fun q => q % W = p % W).card) =
    ∑ r ∈ P.image (fun p => p % W), (P.filter fun p => p % W = r).card ^ 2

/-- Averaged four-prime estimate. The excess over the uniform collision
prediction, weighted by the number of admissible classes, is bounded
in aggregate over the band. The diagonal is included. -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ C k : ℕ, ∀ M : ℕ, ∃ X m e B : ℕ,
    M ≤ X ∧ M ≤ m ∧
    let W := ∏ p ∈ (primesLE (16*m)).erase e, p
    let D := (Icc 1 (C*m)).filter fun (d : ℕ) =>
      2 ∣ d ∧ a * Real.log X < d ∧ (d : ℝ) < b * Real.log X
    let pairs := fun (X d : ℕ) => (Icc X (2*X)).filter fun p => p.Prime ∧ (p+d).Prime
    let admissible := fun (W d : ℕ) => (range W).filter fun r => r.Coprime W ∧ (r+d).Coprime W
    let collisions := fun (W : ℕ) (P : Finset ℕ) =>
      ∑ p ∈ P, (P.filter fun q => q % W = p % W).card
    W < X ∧ B^(k+2) < W^k ∧
    (∑ d ∈ D, (admissible W d).card * collisions W (pairs X d)) <
      ∑ d ∈ D, ((pairs X d).card^2 + B * collisions W (pairs X d))

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_dense_R2.H2 := by
  intro h h' a b ha hab
  obtain ⟨C,k,hC⟩ := h' a b ha hab
  refine ⟨C,k,fun M => ?_⟩
  obtain ⟨X,m,e,B,hX,hm,hw,hB,hs⟩ := hC M
  let W := ∏ p ∈ (primesLE (16*m)).erase e, p
  have wpos : 0 < W := Nat.pos_of_ne_zero (by
    intro hz
    change W < X at hw
    unfold W at hz
    obtain ⟨p,hp,hz'⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).ne_zero hz')
  obtain ⟨d,hd,hlt⟩ := Finset.exists_lt_of_sum_lt hs
  obtain ⟨hd',hev,hl,hu⟩ := mem_filter.mp hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd'
  refine ⟨X,m,e,d,hX,hm,hd1,hev,hd2,hl,hu,hw,?_⟩
  let P := (Icc X (2*X)).filter fun p => p.Prime ∧ (p+d).Prime
  let A := (range W).filter fun r => r.Coprime W ∧ (r+d).Coprime W
  let Q := ∑ p ∈ P, (P.filter fun q => q % W = p % W).card
  change A.card * Q < P.card^2 + B * Q at hlt
  let S := P.image fun p => p % W
  let T := (range W).filter fun r =>
    r.Coprime W ∧ (r+d).Coprime W ∧
      ¬ ∃ p : ℕ, X ≤ p ∧ p ≤ 2*X ∧ p ≡ r [MOD W] ∧ p.Prime ∧ (p+d).Prime
  have sub : S ∪ T ⊆ A := by
    intro r hr
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨hi,hp',hq⟩ := mem_filter.mp hp
      have hw' : W < p := lt_of_lt_of_le hw (mem_Icc.mp hi).1
      have heq : p % W ≡ p [MOD W] := Nat.mod_mod p W
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ wpos), ?_, ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one, heq.gcd_eq]
        exact hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt wpos hw')
      · rw [Nat.coprime_iff_gcd_eq_one, (heq.add_right d).gcd_eq]
        exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt wpos (by omega))
    · obtain ⟨hi,hr₁,hr₂,_⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hi,hr₁,hr₂⟩
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro r hr ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨hi,hpr⟩ := mem_filter.mp hp
    exact (mem_filter.mp ht).2.2.2 ⟨p,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,
      (Nat.mod_mod p W).symm,hpr⟩
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  have bound : P.card^2 ≤ S.card * Q := by
    unfold Q
    let f := fun r => (P.filter fun p => p % W = r).card
    have he : P.card = ∑ r ∈ S, f r :=
      card_eq_sum_card_fiberwise (f := fun p => p % W) (fun p hp => mem_image_of_mem _ hp)
    rw [h W P, he]
    simpa [S, f] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f
  have small : T.card ≤ B := by
    by_contra! ht
    apply (not_le_of_gt hlt)
    calc
      _ ≤ S.card * Q + B * Q :=
        Nat.add_le_add_right bound _
      _ = (S.card + B) * Q := (add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.add_le_add_left ht.le _).trans hc)
  exact lt_of_le_of_lt (Nat.pow_le_pow_left small _) hB

end OMA.R_Erdos5_erdos_5_variants_dense_R2_H2_R1
