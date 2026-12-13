import OMAReductions.R_Erdos660_erdos_660_R2

/-!
Peel off sets of vertices whenever their removal destroys at least one distance
per two removed vertices. This can only increase the signed deficit |P| - 2D(P).
At a terminal set every single distance survives deletion of any two vertices,
and more generally the union of any t distance classes needs more than 2t
vertices to cover its edges. We allow planar terminal sets since peeling can
destroy full affine span.
-/

namespace OMA.R_Erdos660_erdos_660_R2_H2_R1

open scoped EuclideanGeometry

/-- Finite descent, independent of convexity. -/
def H1 : Prop :=
  ∀ P : Finset ℝ³, ∃ Q : Finset ℝ³, Q ⊆ P ∧
    (∀ S : Finset ℝ³, S ⊂ Q →
    S.card + 2 * distinctDistances Q < Q.card + 2 * distinctDistances S) ∧
    P.card + 2 * distinctDistances Q ≤ Q.card + 2 * distinctDistances P

/-- The geometric estimate is needed only on terminal configurations. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ Q : Finset ℝ³, N ≤ Q.card →
    ConvexIndependent ℝ ((↑) : ↥(Q : Set ℝ³) → ℝ³) →
    (∀ S : Finset ℝ³, S ⊂ Q →
    S.card + 2 * distinctDistances Q < Q.card + 2 * distinctDistances S) →
    k * Q.card ≤ 2 * (k + 1) * distinctDistances Q

theorem descent : H1 := by
  intro P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : (∀ S : Finset ℝ³, S ⊂ P →
    S.card + 2 * distinctDistances P < P.card + 2 * distinctDistances S)
    · exact ⟨P, le_rfl, h, le_rfl⟩
    push Not at h
    obtain ⟨S, hs, he⟩ := h
    obtain ⟨Q, hq, ht, hd⟩ := ih S hs
    exact ⟨Q, hq.trans hs.1, ht, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos660_erdos_660_R2.H2 := by
  intro peel bound k
  obtain ⟨N, hN⟩ := bound k
  filter_upwards [Filter.eventually_ge_atTop ((k + 1) * N)] with n hn
  intro P hp hv
  subst n
  obtain ⟨Q, hq, ht, hd⟩ := peel P
  have scaled := Nat.mul_le_mul_left (k + 1) hd
  by_cases h : N ≤ Q.card
  · have hc := hN Q h (hv.1.mono (Finset.coe_subset.mpr hq)) ht
    have hs := Finset.card_le_card hq
    linarith only [scaled, hc, hs]
  · have hs := (Nat.mul_le_mul_left (k + 1) (le_of_not_ge h)).trans hn
    have hz := Nat.zero_le ((k + 1) * (2 * distinctDistances Q))
    linarith only [scaled, hs, hz]

end OMA.R_Erdos660_erdos_660_R2_H2_R1
