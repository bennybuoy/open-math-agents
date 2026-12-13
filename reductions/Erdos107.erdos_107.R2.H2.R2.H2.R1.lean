import OMAReductions.R_Erdos107_erdos_107_R2_H2_R2

namespace OMA.R_Erdos107_erdos_107_R2_H2_R2_H2_R1

open Finset

/-- The finite hexagon problem with pentagon witnesses. -/
def H1 : Prop :=
  ∀ (N : ℕ) (Q : Fin N → ℤ × ℤ),
    let turn (p b q : Fin N) : ℤ :=
      ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) -
        ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1)
    let Clear (S : Finset (Fin N)) : Prop :=
      ∀ b ∈ S, ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < b → b < q → turn p b q < 0 →
        ¬ ((r < b ∧ 0 < turn r b q) ∨ (b < r ∧ 0 < turn p b r))
    let Contains (A : Finset (Fin N)) (m : ℕ) : Prop :=
      ∃ S ⊆ A, S.card = m ∧ Clear S
    StrictMono (fun i => (Q i).1) →
    (∀ i j k : Fin N, i < j → j < k → turn i j k ≠ 0) →
    ∀ A : Finset (Fin N), A.card = 17 →
      (∀ B ⊆ A, B.card = 9 → Contains B 5) → Contains A 6

/-- In a k-gon-free set, the hypergraph of (k-1)-gons admits a
transversal of size strictly less than half the ground set. -/
def H2 : Prop :=
  ∀ (k : ℕ), 7 ≤ k → ∀ (N : ℕ) (Q : Fin N → ℤ × ℤ),
    let turn (p b q : Fin N) : ℤ :=
      ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) -
        ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1)
    let Clear (S : Finset (Fin N)) : Prop :=
      ∀ b ∈ S, ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < b → b < q → turn p b q < 0 →
        ¬ ((r < b ∧ 0 < turn r b q) ∨ (b < r ∧ 0 < turn p b r))
    let Contains (A : Finset (Fin N)) (m : ℕ) : Prop :=
      ∃ S ⊆ A, S.card = m ∧ Clear S
    StrictMono (fun i => (Q i).1) →
    (∀ i j k : Fin N, i < j → j < k → turn i j k ≠ 0) →
    ∀ A : Finset (Fin N), A.card = 2 ^ (k - 2) + 1 →
      (∀ B ⊆ A, B.card = 9 → Contains B 5) →
      ¬ Contains A k →
      ∃ T ⊆ A, 2 * T.card < A.card ∧
        ∀ S ⊆ A, S.card = k - 1 → Clear S → ∃ x ∈ S, x ∈ T

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R2_H2_R2.H2 := by
  intro h₁ h₂ n hn Q mono nz pent
  let N := 2 ^ (n - 2) + 1
  let turn (p b q : Fin N) : ℤ :=
    ((Q b).1 - (Q p).1) * ((Q q).2 - (Q b).2) -
      ((Q b).2 - (Q p).2) * ((Q q).1 - (Q b).1)
  let Clear (S : Finset (Fin N)) : Prop :=
    ∀ b ∈ S, ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < b → b < q → turn p b q < 0 →
      ¬ ((r < b ∧ 0 < turn r b q) ∨ (b < r ∧ 0 < turn p b r))
  let Contains (A : Finset (Fin N)) (m : ℕ) : Prop :=
    ∃ S ⊆ A, S.card = m ∧ Clear S
  have nine : ∀ B : Finset (Fin (2 ^ (n - 2) + 1)), B.card = 9 → Contains B 5 := by
    intro B hB
    obtain ⟨S, sub, card, safe⟩ := pent B hB
    refine ⟨S, sub, card, ?_⟩
    intro b hb p hp q hq r hr pb bq neg opp
    apply safe b hb
    refine ⟨⟨p, hp, q, hq, pb, bq, neg⟩, ?_⟩
    rcases opp with ⟨rb, pos⟩ | ⟨br, pos⟩
    · exact ⟨r, hr, q, hq, rb, bq, pos⟩
    · exact ⟨p, hp, r, hr, pb, br, pos⟩
  have grow : ∀ m : ℕ, 6 ≤ m → ∀ A : Finset (Fin N),
      A.card = 2 ^ (m - 2) + 1 → Contains A m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro A hA
      exact h₁ N Q mono nz A hA (fun B _ => nine B)
    | succ k hk ih =>
      intro A hA
      by_contra bad
      obtain ⟨T, sub, small, hit⟩ :=
        h₂ (k+1) (by omega) N Q mono nz A hA (fun B _ => nine B) bad
      rw [show k + 1 - 2 = k - 2 + 1 by omega, pow_succ] at hA
      have size : 2 ^ (k - 2) + 1 ≤ (A \ T).card := by
        rw [Finset.card_sdiff_of_subset sub]
        omega
      obtain ⟨B, hB, card⟩ := Finset.exists_subset_card_eq size
      obtain ⟨S, hS, cs, good⟩ := ih B card
      have incl := hS.trans hB
      obtain ⟨x, hx, xt⟩ := hit S (incl.trans Finset.sdiff_subset) cs good
      exact (Finset.mem_sdiff.mp (incl hx)).2 xt

  obtain ⟨S, _, card, good⟩ :=
    grow n hn univ (by simp [N])
  refine ⟨S, card, ?_⟩
  rintro b hb ⟨⟨p, hp, q, hq, pb, bq, neg⟩, ⟨a, ha, c, hc, ab, bc, pos⟩⟩
  -- The cross chord p-c shares an endpoint with each witness.
  rcases lt_or_gt_of_ne (nz p b c pb bc) with pc | pc
  · exact good b hb p hp c hc a ha pb bc pc (.inl ⟨ab, pos⟩)
  · exact good b hb p hp q hq c hc pb bq neg (.inr ⟨bc, pc⟩)

end OMA.R_Erdos107_erdos_107_R2_H2_R2_H2_R1
