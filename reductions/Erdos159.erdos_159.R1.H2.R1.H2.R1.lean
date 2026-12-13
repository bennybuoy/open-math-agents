import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1

namespace OMA.R_Erdos159_erdos_159_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

/-- Greedy pruning works for arbitrary disjoint blocks. Whenever a vertex reaches
fewer than d other blocks, select it and discard its block and all blocks it
reaches. Selected vertices are independent and each step costs at most d blocks. -/
def H1 : Prop :=
  ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)) (F : Finset (Finset (Fin m))),
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    (∀ U ∈ F, ∀ W ∈ F, U ≠ W → Disjoint U W) →
    n*d < F.card →
    ∃ T ⊆ F, T.Nonempty ∧ ∀ U ∈ T, ∀ x ∈ U, d ≤ (T.filter fun W => W ≠ U ∧ ∃ y ∈ W, G.Adj x y).card

/-- A sublinear bound on the minimum external degree in a nonempty triangle
factor. Only incidences within the factor count, regardless of ambient degrees. -/
def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)) (T : Finset (Finset (Fin m))),
      1 ≤ n → ¬ (cycleGraph 4).IsContained G →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      T.Nonempty → (∀ U ∈ T, G.IsNClique 3 U) →
      (∀ U ∈ T, ∀ W ∈ T, U ≠ W → Disjoint U W ∧
        ∀ a ∈ U, ∀ c ∈ U, ∀ b ∈ W, ∀ e ∈ W,
          G.Adj a b → G.Adj c e → a = c ∧ b = e) →
      (∀ U ∈ T, ∀ x ∈ U, d ≤ (T.filter fun W => W ≠ U ∧ ∃ y ∈ W, G.Adj x y).card) →
      (d+1)^k ≤ A^k * n^(k-1)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H2_R1.H2 := by
  rintro prune ⟨k,A,hk,hA,bound⟩
  refine ⟨k,6*A,hk,by omega,?_⟩
  rintro n m G S hn free ind _ ⟨F,cover,tri,sep⟩
  have size : S.card ≤ 6 * F.card := by
    have h : (F.biUnion id).card ≤ ∑ U ∈ F, (id U).card :=
      Finset.card_biUnion_le
    have eq : (∑ U ∈ F, (id U).card) = ∑ _U ∈ F, (3 : ℕ) :=
      Finset.sum_congr rfl fun U hu => (tri U hu).2.2
    rw [eq, Finset.sum_const, smul_eq_mul] at h
    omega
  by_cases empty : F.card = 0
  · have hs : S.card = 0 := by omega
    rw [hs, zero_pow (by omega : k ≠ 0)]
    exact Nat.zero_le _
  let d := (F.card - 1) / n
  have small : n*d < F.card := by
    have h := Nat.mul_div_le (F.card - 1) n
    unfold d
    omega
  obtain ⟨T,sub,ne,dense⟩ :=
    prune n m d G F ind (fun U hu W hw e => (sep U hu W hw e).1) small
  have gain := bound n m d G T hn free ind ne (fun U hu => (tri U (sub hu)).2)
    (fun U hu W hw => sep U (sub hu) W (sub hw)) dense
  have upper : F.card ≤ n*(d+1) := by
    have h := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self d :
      (F.card - 1) / n < d+1)
    rw [Nat.mul_comm (d+1) n] at h
    rw [Nat.mul_succ] at h ⊢
    omega
  calc
    S.card ^ k ≤ (6 * (n * (d+1))) ^ k :=
      Nat.pow_le_pow_left (size.trans (Nat.mul_le_mul_left _ upper)) _
    _ = 6^k * (n^k * (d+1)^k) := by rw [mul_pow, mul_pow]
    _ ≤ 6^k * (n^k * (A^k * n^(k-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gain)
    _ = (6*A)^k * n^(2*k-1) := by
      rw [show 2*k-1 = k+(k-1) by omega, pow_add, mul_pow]
      ring

end OMA.R_Erdos159_erdos_159_R1_H2_R1_H2_R1
