import OMAReductions.R_Erdos943_erdos_943_R1

namespace OMA.R_Erdos943_erdos_943_R1_H2_R3

open scoped Classical

-- Split each odd prime exponent e ≥ 3 as 3 + 2t. Use b = 1 at zero.
def H1 : Prop :=
  ∀ x : ℕ, (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) →
    ∃ b u : ℕ, Squarefree b ∧ (u = 0 → b = 1) ∧ x = b ^ 3 * u ^ 2

-- Count only distinct first cube factors, ignoring all multiplicities.
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ B : Finset ℕ, B.card ^ k ≤ n ∧
      ∀ b c u v : ℕ, Squarefree b → Squarefree c →
        (u = 0 → b = 1) → (v = 0 → c = 1) →
        b ^ 3 * u ^ 2 + c ^ 3 * v ^ 2 = n → b ∈ B

-- Uniform multiplicity bound for a single positive diagonal binary form.
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ M : ℕ, M ^ k ≤ n ∧ ∀ a d : ℕ, 0 < a → 0 < d →
      ((Finset.range (n + 1)).filter fun x =>
        ∃ u v : ℕ, x = a * u ^ 2 ∧ x + d * v ^ 2 = n).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos943_erdos_943_R1.H2 := by
  intro splitPower supportBound formBound k hk
  obtain ⟨N, hN⟩ := supportBound (k * 3) (by omega)
  obtain ⟨L, hL⟩ := formBound (k * 3) (by omega)
  refine ⟨max N L, fun n hn => ?_⟩
  obtain ⟨B, hB, memB⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨M, hM, bound⟩ := hL n (le_trans (le_max_right _ _) hn)
  let S := B.filter Squarefree
  let F := fun t : ℕ × ℕ => (Finset.range (n + 1)).filter fun x =>
    ∃ u v : ℕ, x = t.1 ^ 3 * u ^ 2 ∧ x + t.2 ^ 3 * v ^ 2 = n
  have hc : ((S ×ˢ S).biUnion F).card ≤ B.card * B.card * M := by
    refine (Finset.card_biUnion_le_card_mul _ _ M ?_).trans ?_
    · intro t ht
      obtain ⟨hb, hd⟩ := Finset.mem_product.mp ht
      exact bound _ _ (pow_pos (Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2.ne_zero) _)
        (pow_pos (Nat.pos_of_ne_zero (Finset.mem_filter.mp hd).2.ne_zero) _)
    · rw [Finset.card_product]
      have hs : S.card ≤ B.card := Finset.card_filter_le _ _
      gcongr
  refine le_trans (Nat.pow_le_pow_left (le_trans (Finset.card_le_card ?_) hc) k) ?_
  · intro x hx
    obtain ⟨hr, hx, hy⟩ := Finset.mem_filter.mp hx
    obtain ⟨b, u, hb, hu, ex⟩ := splitPower x hx
    obtain ⟨c, v, hd, hv, ey⟩ := splitPower (n - x) hy
    have hxn := Finset.mem_range.mp hr
    have e : b ^ 3 * u ^ 2 + c ^ 3 * v ^ 2 = n := by rw [← ex, ← ey]; omega
    have mb := memB b c u v hb hd hu hv e
    have mc := memB c b v u hd hb hv hu ((Nat.add_comm _ _).trans e)
    exact Finset.mem_biUnion.mpr ⟨(b,c), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨mb, hb⟩, Finset.mem_filter.mpr ⟨mc, hd⟩⟩,
      Finset.mem_filter.mpr ⟨hr, u, v, ex, by change x + c ^ 3 * v ^ 2 = n; rwa [ex]⟩⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Nat.zero_le n)
    rw [← pow_mul, mul_pow, mul_pow, pow_succ n 2, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hB hB) hM

end OMA.R_Erdos943_erdos_943_R1_H2_R3
