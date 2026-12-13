import OMAReductions.R_Erdos714_erdos_714_R2

/-!
Use a matrix with a positive surplus of entries over full rectangles.
One deletion per rectangle suffices, even when rectangles overlap.
Only matrices of order q^r for dyadic q are needed.
-/

namespace OMA.R_Erdos714_erdos_714_R2_H2_R1

open SimpleGraph Finset

/-- Incidence graph lemma. Use disjoint copies of the row and column indices
and pad with isolated vertices. -/
def H1 : Prop :=
  ∀ r m n : ℕ, 2 ≤ r → 2 * m ≤ n →
    ∀ E : Finset (Fin m × Fin m),
      (∀ A B : Finset (Fin m), A.card = r → B.card = r → ¬ A ×ˢ B ⊆ E) →
      E.card ≤ extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))

/-- The construction problem. The family F lists all full rectangles
and may overcount them by including additional nonempty rectangles. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D K : ℕ, 0 < D ∧ ∀ k : ℕ, K ≤ k →
    let q := 2 ^ k
    let m := q ^ r
    ∃ E : Finset (Fin m × Fin m), ∃ F : Finset (Finset (Fin m) × Finset (Fin m)),
      (∀ p ∈ F, (p.1 ×ˢ p.2).Nonempty) ∧
      (∀ A B : Finset (Fin m), A.card = r → B.card = r → A ×ˢ B ⊆ E → (A,B) ∈ F) ∧
      q ^ (2 * r - 1) ≤ D * (E.card - F.card)

theorem main : H1 → H2 → OMA.R_Erdos714_erdos_714_R2.H2 := by
  intro transfer construct r hr
  obtain ⟨D, K, hD, build⟩ := construct r hr
  let b := 2 ^ r
  let d := 2 * r - 1
  have hb : 1 < b := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : r ≠ 0)
  let L := (2 * b) ^ d
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L * D, 2 * b ^ K, by positivity, ?_⟩
  intro n hn
  have hK : b ^ K ≤ n / 2 := by omega
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
    (le_trans (Nat.one_le_pow K b (by omega)) hK) hb
  have hkk : K ≤ k := by
    by_contra! h
    exact hk'.not_ge ((Nat.pow_le_pow_right (by omega : 0 < b) h).trans hK)
  let q := 2 ^ k
  have heq : b ^ k = q ^ r := by
    unfold b q
    rw [← pow_mul, ← pow_mul, Nat.mul_comm r k]
  rw [pow_succ, heq] at hk'
  rw [heq] at hk
  obtain ⟨E, F, hne, cover, surplus⟩ := build k hkk
  choose pick hpick using hne
  let T := F.attach.image (fun p => pick p.val p.property)
  have ht : T.card ≤ F.card := card_image_le.trans (le_of_eq card_attach)
  have clean : ∀ A B : Finset (Fin (q ^ r)), A.card = r → B.card = r →
      ¬ A ×ˢ B ⊆ E \ T := by
    intro A B ha hc sub
    have h := cover A B ha hc (sub.trans sdiff_subset)
    exact (mem_sdiff.mp (sub (hpick (A,B) h))).2
      (mem_image.mpr ⟨⟨(A,B),h⟩, mem_attach _ _, rfl⟩)
  have bound := transfer r (q ^ r) n hr (by omega) (E \ T) clean
  have loss : E.card - F.card ≤ (E \ T).card := by
    have aux : E.card ≤ (E \ T).card + T.card := card_le_card_sdiff_add_card
    omega
  let x := extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))
  have hx : q ^ d ≤ D * x := surplus.trans (Nat.mul_le_mul_left D (loss.trans bound))
  have hn' : n ≤ 2 * b * q ^ r := by
    rw [mul_assoc, mul_comm b]
    omega
  calc
    n ^ d ≤ (2 * b * q ^ r) ^ d := Nat.pow_le_pow_left hn' d
    _ = L * (q ^ d) ^ r := by rw [mul_pow, ← pow_mul, Nat.mul_comm r d, pow_mul]
    _ ≤ L ^ r * (D * x) ^ r := Nat.mul_le_mul
      (by simpa using Nat.pow_le_pow_right hL (show 1 ≤ r by omega))
      (Nat.pow_le_pow_left hx r)
    _ = (L * D) ^ r * x ^ r := by rw [mul_pow, mul_pow, mul_assoc]

end OMA.R_Erdos714_erdos_714_R2_H2_R1
