import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → p ^ 2 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ A : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n ≤ A → n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2.H1 := by
  classical
  intro hprime hbounded
  let P := (Finset.range 128).filter (fun p => Nat.Prime p ∧ p ≠ 2)
  have hex : ∀ p ∈ P, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ^ 2 ∣ n → padicValNat 2 n ≤ A := by
    intro p hp
    obtain ⟨hr, hpr, hodd⟩ := Finset.mem_filter.mp hp
    exact hprime p hpr hodd (Finset.mem_range.mp hr)
  choose bound hb using hex
  obtain ⟨M, hM⟩ := hbounded (P.attach.sup fun p => bound p.val p.property)
  refine ⟨M, ?_⟩
  intro n hn _ S hS hsmall
  obtain ⟨p, hp, hlt⟩ := hsmall
  obtain ⟨hpr, hodd, hd⟩ := (hS p).mp hp
  have hmem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpr, hodd⟩
  apply hM n hn
  exact (hb p hmem n hn hd).trans
    (Finset.le_sup (f := fun q : {x // x ∈ P} => bound q.val q.property)
      (P.mem_attach ⟨p, hmem⟩))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2
