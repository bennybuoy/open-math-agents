import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1

namespace OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R2

open SimpleGraph
open scoped Classical

/-- Greedy packing lemma for arbitrary graphs. Remove stars until d are
found or the remainder has maximum degree below d. In the latter case
greedy independent set selection deletes at most d vertices per choice. -/
def H1 : Prop :=
  ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)),
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    d*(d+1) + n*d ≤ S.card → (∃ F : Finset (Finset (Fin m)), F.card = d ∧
    (∀ B ∈ F, B ⊆ S ∧ B.card = d+1 ∧ ∃ x ∈ B, ∀ y ∈ B, y ≠ x → G.Adj x y) ∧
    (∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C))

/-- Power gain for the number of rows in a square star packing.
Within each row the leaves are independent by triangle exclusion.
Between two leaf sets the edges form a matching by four-cycle exclusion. -/
def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)),
      1 ≤ n → 1 ≤ d → ¬ (cycleGraph 4).IsContained G →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) → (∃ F : Finset (Finset (Fin m)), F.card = d ∧
    (∀ B ∈ F, B ⊆ S ∧ B.card = d+1 ∧ ∃ x ∈ B, ∀ y ∈ B, y ≠ x → G.Adj x y) ∧
    (∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C)) →
      d ^ k ≤ A ^ k * n ^ (k-1)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H1_R1.H2 := by
  intro pack bound
  obtain ⟨k,A,hk,hA,estimate⟩ := bound
  refine ⟨k,64*A,hk,by omega,?_⟩
  intro n m G S hn free ind deg tri
  let d := S.card / (32*n)
  have lo : 32*n*d ≤ S.card := Nat.mul_div_le _ _
  have hi : S.card < 32*n*(d+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 32*n)).mp (Nat.lt_succ_self d)
  have upper : S.card ≤ 32*n*n := by
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    obtain ⟨a,b⟩ := deg x hx
    calc
      _ ≤ _ := a
      _ ≤ 16*n*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have dn : d ≤ n := Nat.le_of_mul_le_mul_left (lo.trans upper) (by positivity)
  have size : d*(d+1) + n*d ≤ S.card := by
    apply le_trans _ lo
    rw [Nat.mul_comm d (d+1), ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have moment : (d+1)^k ≤ (2*A)^k * n^(k-1) := by
    by_cases hd : 1 ≤ d
    · have h := estimate n m d G S hn hd free ind tri (pack n m d G S ind size)
      calc
        _ ≤ (2*d)^k := Nat.pow_le_pow_left (by omega) _
        _ = 2^k*d^k := mul_pow _ _ _
        _ ≤ 2^k*(A^k*n^(k-1)) := Nat.mul_le_mul_left _ h
        _ = _ := by rw [mul_pow, mul_assoc]
    · have z : d = 0 := Nat.eq_zero_of_not_pos hd
      rw [z,zero_add,one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (32*n*(d+1))^k := Nat.pow_le_pow_left hi.le _
    _ = (32*n)^k*(d+1)^k := mul_pow _ _ _
    _ ≤ (32*n)^k*((2*A)^k*n^(k-1)) := Nat.mul_le_mul_left _ moment
    _ = (64*A)^k*n^(2*k-1) := by
      rw [show 2*k-1 = k+(k-1) by omega, pow_add, show 64*A = 32*(2*A) by ring,
        mul_pow 32 n, mul_pow 32 (2*A)]
      ring

end OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R2
