import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1

/-! Small prime carry deficits and the remaining large prime density estimate. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3

open scoped Classical

def H1 : Prop :=
  ∀ k C : ℕ, ∃ T : ℕ, ∀ N ≥ T,
    C * ((Finset.range N).filter fun a => ¬ (∀ i ∈ Finset.range (k + 2),
      ∀ p : ℕ, p ≤ k + 2 → p.Prime → p ∣ a + i + 1 →
        (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card)).card ≤ N

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, k + 2 < p → p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro small large k hk hw
  obtain ⟨d, hd, hlarge⟩ := large k hk hw
  obtain ⟨T, hsmall⟩ := small k (2*d)
  refine ⟨2*d, by omega, fun M => ?_⟩
  obtain ⟨N, hN, hA⟩ := hlarge (max M T)
  have hB := hsmall N (le_trans (le_max_right M T) hN)
  refine ⟨N, le_trans (le_max_left M T) hN, ?_⟩
  generalize hlargeSet : ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, k + 2 < p → p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card) = A at hA
  generalize hbadSet : ((Finset.range N).filter fun a => ¬ (∀ i ∈ Finset.range (k + 2),
      ∀ p : ℕ, p ≤ k + 2 → p.Prime → p ∣ a + i + 1 →
        (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card)) = B at hB
  generalize hallSet : ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card) = S
  have hsub : A ⊆ S ∪ B := by
    rw [← hlargeSet, ← hbadSet, ← hallSet]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter] at *
    by_cases hs : ∀ i ∈ Finset.range (k + 2), ∀ p : ℕ, p ≤ k + 2 →
      p.Prime → p ∣ a + i + 1 → (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card
    · exact Or.inl ⟨ha.1, fun i hi p hp hdiv =>
        (le_or_gt p (k + 2)).elim (fun h => hs i hi p h hp hdiv)
          (fun h => ha.2 i hi p h hp hdiv)⟩
    · exact Or.inr ⟨ha.1, hs⟩
  have hc := Nat.mul_le_mul_left d ((Finset.card_le_card hsub).trans
    (Finset.card_union_le S B))
  rw [Nat.mul_add] at hc
  simp only [Nat.mul_assoc] at *
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3
