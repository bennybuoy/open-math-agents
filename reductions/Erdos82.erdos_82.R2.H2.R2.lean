import OMAReductions.R_Erdos82_erdos_82_R2

/-!
Split on the existence of a large induced subgraph without a homogeneous pair
of relative size 2^(-t). In the other case one can split recursively for 2t
levels, spending at most t binary digits of size per level.
-/

namespace OMA.R_Erdos82_erdos_82_R2_H2_R2

open SimpleGraph

/-- Elementary branch. Choose a vertex in each leaf of the splitting tree.
The product of clique and independence numbers at a node is at least the
sum of the children's products (one parameter adds and the other takes
at least the maximum). Thus one parameter reaches 2^t at the root. -/
def H1 : Prop :=
  ∀ (t n : ℕ), 2 ^ (4 * t ^ 2) ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ U : Finset (Fin n), 2 ^ (2 * t ^ 2) ≤ U.card →
      ∃ A B : Finset (Fin n), A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
        U.card ≤ 2 ^ t * A.card ∧ U.card ≤ 2 ^ t * B.card ∧
        ((∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b))) →
    ∃ S : Subgraph G, Erdos82.IsRegularInduced S ∧ 2 ^ t ≤ S.verts.ncard

/-- Mixed branch. Every two disjoint sets of the indicated relative size
in U see both an edge and a nonedge. Only this class needs a new bound. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ T : ℕ, ∀ t ≥ T, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)), 2 ^ (2 * t ^ 2) ≤ U.card →
    (∀ A B : Finset (Fin n), A ⊆ U → B ⊆ U → Disjoint A B →
      U.card ≤ 2 ^ t * A.card → U.card ≤ 2 ^ t * B.card →
      (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)) →
    ∃ S : Subgraph G, S.verts ⊆ (U : Set (Fin n)) ∧
      Erdos82.IsRegularInduced S ∧ K * (t + 1) ^ 2 ≤ S.verts.ncard

lemma growth (t : ℕ) (ht : 12 ≤ t) : t * (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    nlinarith [Nat.mul_le_mul_right t ht,
      Nat.mul_le_mul_right (t ^ 2) ht]

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R2.H2 := by
  intro split mixed M
  obtain ⟨T, hT⟩ := mixed (M * 4)
  let L := T + M * 4 + 12
  refine ⟨2 ^ (4 * L ^ 2), ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  let t := Nat.sqrt (Nat.log 2 n / 4)
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hLt : L ≤ t := Nat.le_sqrt'.mpr (by omega)
  have low : 2 ^ (4 * t ^ 2) ≤ n := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mp
    have : t ^ 2 ≤ Nat.log 2 n / 4 := Nat.sqrt_le' _
    omega
  have high : Nat.log 2 n + 1 ≤ 4 * (t + 1) ^ 2 := by
    have : Nat.log 2 n / 4 < (t + 1) ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have bound : M * (Nat.log 2 n + 1) ≤ M * 4 * (t + 1) ^ 2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left M high
  unfold Erdos82.F
  apply le_csSup
  · refine ⟨n, ?_⟩
    intro k hk
    obtain ⟨S, _, hS⟩ := hk (⊥ : SimpleGraph (Fin n))
    exact hS.trans (by simpa using Set.ncard_le_card S.verts)
  intro G
  by_cases h : ∀ U : Finset (Fin n), 2 ^ (2 * t ^ 2) ≤ U.card →
      ∃ A B : Finset (Fin n), A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
        U.card ≤ 2 ^ t * A.card ∧ U.card ≤ 2 ^ t * B.card ∧
        ((∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b))
  · obtain ⟨S, reg, size⟩ := split t n low G h
    unfold L at hLt
    exact ⟨S, reg, bound.trans ((Nat.mul_le_mul_right _ (show M * 4 ≤ t by omega)).trans
      ((growth t (by omega)).trans size))⟩
  · push Not at h
    obtain ⟨U, hu, hm⟩ := h
    unfold L at hLt
    obtain ⟨S, _, reg, size⟩ := hT t (by omega) n G U hu (by
      intro A B ha hb hd hA hB
      exact (hm A B ha hb hd hA hB).symm)
    exact ⟨S, reg, bound.trans size⟩

end OMA.R_Erdos82_erdos_82_R2_H2_R2
