import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R2

def H1 : Prop :=
  ∃ B : ℕ, ∀ q n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 126 ≤ S.card → q ∈ S → (∀ z ∈ S, q ≤ z) → q < S.card + 3 →
    q ≤ B

def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 126 ≤ S.card → q ∈ S → (∀ z ∈ S, q ≤ z) → q < S.card + 3 →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2.H2 := by
  rintro ⟨B, hB⟩ h
  choose K hK using h
  let counts := Finset.range ((Finset.range (B + 1)).sup K + 1)
  have hf := counts.finite_toSet.biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨M, hM⟩ := hf.bddAbove
  refine ⟨M, ?_⟩
  intro n hn hs S hS hlarge hc hw
  obtain ⟨z, hz, hlt⟩ := hw
  let q := S.min' ⟨z, hz⟩
  have hq : q ∈ S := S.min'_mem _
  have hmin : ∀ p ∈ S, q ≤ p := fun p hp => S.min'_le p hp
  have hsmall := lt_of_le_of_lt (hmin z hz) hlt
  have hb := hB q n hn hs S hS hlarge hc hq hmin hsmall
  have hk := hK q n hn hs S hS hlarge hc hq hmin hsmall
  have hsup := Finset.le_sup (f := K) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
  apply (Nat.div_le_self _ _).trans
  apply hM
  have hmem : n.primeFactors.card ∈ counts := Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hsup))
  exact Set.mem_biUnion (x := n.primeFactors.card) (show n.primeFactors.card ∈ (counts : Set ℕ) from hmem)
    (show n ∈ {m : ℕ | Erdos1052.IsUnitaryPerfect m ∧ m.primeFactors.card = n.primeFactors.card} from ⟨hn, rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R2
